import FictionetLayerLink
import CallTime
import RfcFormLinkCalls
import RfcFormLinkReading
import LayerRfc
import LinkLayer.Lemmas.StationSend
import LinkLayer.Lemmas.Nd.HostRfc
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
  (`StateInv.flush_expired`). -/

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

private theorem fail_due_arp_skip (s : ArrayLink) (t : U64) (index : Usize) (row : Neighbour)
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

/-- The first empty scan skips slots which still carry a cooldown deadline. -/
theorem first_fresh_arp_neighbour_read (s : ArrayLink) :
    ∃ index, fictionet_layer_link.Link.first_empty Mem s = ok index ∧
      index.val ≤ 8 ∧
      (index.val < 8 → ∃ row, s.neighbours.val[index.val]? = some row ∧
        row.kept = .Empty ∧ row.until = 0#u64) ∧
      (∀ prior, prior < index.val → ∀ row, s.neighbours.val[prior]? = some row →
        ¬ (row.kept = .Empty ∧ row.until = 0#u64)) := by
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
  unfold fictionet_layer_link.Link.first_empty
  rw [mem_nb_ref, Std.bind_ok, run]
  exact ⟨index, rfl, bound, found, fun prior => skipped prior (Nat.zero_le _)⟩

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

/-- Slot selection uses a fresh row before considering reusable expired rows. -/
theorem free_arp_place_read (s : ArrayLink) (now : U64) :
    ∃ index, fictionet_layer_link.Link.free_place Mem s now = ok index ∧ index.val ≤ 8 ∧
      (index.val < 8 → ∃ row, s.neighbours.val[index.val]? = some row ∧
        (row.kept = .Empty ∧ row.until = 0#u64 ∨ ArpSlotReusable row now)) ∧
      (index.val = 8 → ∀ row ∈ s.neighbours.val,
        ¬ (row.kept = .Empty ∧ row.until = 0#u64) ∧ ¬ ArpSlotReusable row now) := by
  have count : fictionet_layer_link.Link.neighbours_len Mem s = ok 8#usize := by
    unfold fictionet_layer_link.Link.neighbours_len
    simp only [array_as_ref_eq, Std.bind_ok, ok.injEq]
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Array.val_to_slice, s.neighbours.property]
  obtain ⟨fresh, scan, freshBound, foundFresh, skippedFresh⟩ := first_fresh_arp_neighbour_read s
  unfold fictionet_layer_link.Link.free_place
  rw [scan, Std.bind_ok, count, Std.bind_ok]
  by_cases inside : fresh < 8#usize
  · rw [ite_eq_left inside]
    refine ⟨fresh, rfl, freshBound, ?_, fun full => by scalar_tac⟩
    intro small
    obtain ⟨row, entry, freshRow⟩ := foundFresh small
    exact ⟨row, entry, Or.inl freshRow⟩
  · rw [ite_eq_right inside]
    unfold fictionet_layer_link.Link.first_free
    rw [count, Std.bind_ok]
    obtain ⟨index, run, -, upper, found, skipped⟩ :=
      first_reusable_arp_neighbour_read s now 8 0#usize (by decide) (by decide)
    refine ⟨index, run, upper, ?_, ?_⟩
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

/-! ## Ring buffer helpers -/

/-- Elements of a ring buffer of capacity `cap`, in FIFO order. -/
def ringElems {α : Type} [Inhabited α] (buf : List α) (start len cap : Nat) : List α :=
  (List.range len).map fun i => buf.getD ((start + i) % cap) default

theorem ringElems_zero {α : Type} [Inhabited α] (buf : List α) (start cap : Nat) :
    ringElems buf start 0 cap = [] := rfl

theorem ringElems_pop {α : Type} [Inhabited α] (buf : List α) (start len cap : Nat)
    (hcap : 0 < cap) :
    ringElems buf start (len + 1) cap =
      buf.getD (start % cap) default :: ringElems buf ((start + 1) % cap) len cap := by
  unfold ringElems
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  refine congrArg₂ List.cons (by simp) ?_
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  congr 1
  rw [Nat.add_mod ((start + 1) % cap) i cap, Nat.mod_mod, ← Nat.add_mod]
  congr 1
  omega

theorem ringElems_push {α : Type} [Inhabited α] (buf : List α) (start len cap : Nat) (x : α)
    (hbuf : buf.length = cap) (hstart : start < cap) (hlen : len < cap) :
    ringElems (buf.set ((start + len) % cap) x) start (len + 1) cap =
      ringElems buf start len cap ++ [x] := by
  unfold ringElems
  rw [List.range_succ, List.map_append, List.map_singleton]
  congr 1
  · apply List.map_congr_left
    intro i hi
    simp only [List.mem_range] at hi
    have hne : (start + i) % cap ≠ (start + len) % cap := by
      intro heq
      have h1 : (start + i) % cap = if start + i < cap then start + i else start + i - cap := by
        split <;> rename_i hc
        · exact Nat.mod_eq_of_lt hc
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have h2 : (start + len) % cap = if start + len < cap then start + len else start + len - cap := by
        split <;> rename_i hc
        · exact Nat.mod_eq_of_lt hc
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2] at heq
      split at heq <;> split at heq <;> omega
    have hlt1 : (start + i) % cap < buf.length := by rw [hbuf]; exact Nat.mod_lt _ (by omega)
    have hlt2 : (start + i) % cap < (buf.set ((start + len) % cap) x).length := by
      rw [List.length_set]; exact hlt1
    rw [LinkStationSend.getD_eq _ _ _ hlt2, LinkStationSend.getD_eq _ _ _ hlt1,
      List.getElem_set_ne (Ne.symm hne)]
  · have hlt : (start + len) % cap < (buf.set ((start + len) % cap) x).length := by
      rw [List.length_set, hbuf]; exact Nat.mod_lt _ (by omega)
    rw [LinkStationSend.getD_eq _ _ _ hlt, List.getElem_set_self]

/-- Enqueuing with room appends exactly one item to the native upward queue. -/
theorem queue_up_spec (s : ArrayLink) (item : OwedUp) (limit : Usize)
    (hs : s.owed_up_start.val < 32) (capacity : limit.val ≤ 32)
    (hlen : s.owed_up_len.val < limit.val) :
    ∃ s', fictionet_layer_link.Link.queue_up Mem s item limit = ok (true, s') ∧
      s'.owed_up_start = s.owed_up_start ∧
      s'.owed_up_len.val = s.owed_up_len.val + 1 ∧
      s' = { s with owed_up := s'.owed_up, owed_up_len := s'.owed_up_len } ∧
      ringElems s'.owed_up.val s'.owed_up_start.val s'.owed_up_len.val 32 =
        ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32 ++ [item] := by
  unfold fictionet_layer_link.Link.queue_up
  have hlt : s.owed_up_len < limit := hlen
  rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
  obtain ⟨at', hat, hatv⟩ := LinkStationSend.ok_of_spec
    (Usize.add_spec (x := s.owed_up_start) (y := s.owed_up_len) (by scalar_tac))
  rw [hat, Std.bind_ok, up_capacity_spec, Std.bind_ok]
  obtain ⟨at1, hat1, hat1v⟩ : ∃ at1 : Usize,
      (if at' ≥ 32#usize then at' - 32#usize else ok at') = ok at1 ∧
      at1.val = (s.owed_up_start.val + s.owed_up_len.val) % 32 := by
    by_cases hge : at' ≥ 32#usize
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hge)]
      obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
        (Usize.sub_spec (x := at') (y := 32#usize) (by scalar_tac))
      refine ⟨r, hr, ?_⟩
      have h1 : s.owed_up_start.val + s.owed_up_len.val ≥ 32 := by scalar_tac
      have h2 : s.owed_up_start.val + s.owed_up_len.val - 32 < 32 := by omega
      rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt h2]; scalar_tac
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hge)]
      refine ⟨at', rfl, ?_⟩
      have hlt32 : s.owed_up_start.val + s.owed_up_len.val < 32 := by
        have : ¬ (at'.val ≥ 32) := fun hc => hge (by scalar_tac)
        omega
      rw [Nat.mod_eq_of_lt hlt32]; omega
  rw [hat1, Std.bind_ok]
  have hat1_32 : at1.val < 32 := by rw [hat1v]; omega
  have size : s.owed_up.val.length = 32 := s.owed_up.property
  obtain ⟨arr1, harr1, harr1v⟩ := LinkStationSend.ok_of_spec
    (Array.update_spec s.owed_up at1 item (by simpa [size] using hat1_32))
  rw [harr1, Std.bind_ok]
  obtain ⟨len1, hlen1, hlen1v⟩ := LinkStationSend.ok_of_spec
    (Usize.add_spec (x := s.owed_up_len) (y := 1#usize) (by scalar_tac))
  rw [hlen1, Std.bind_ok]
  let s' : ArrayLink := { s with owed_up := arr1, owed_up_len := len1 }
  refine ⟨s', rfl, rfl, by scalar_tac, rfl, ?_⟩
  have hbv : s'.owed_up.val = s.owed_up.val.set ((s.owed_up_start.val + s.owed_up_len.val) % 32) item := by
    change arr1.val = _
    have setValue : (s.owed_up.set at1 item).val = s.owed_up.val.set at1.val item := by
      simp [Std.Array.set]
    rw [harr1v, setValue, hat1v]
  have hlen_eq : s'.owed_up_len.val = s.owed_up_len.val + 1 := by scalar_tac
  rw [hbv, hlen_eq]
  exact ringElems_push s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32 item s.owed_up.property hs (by omega)

/-- Ordinary notices use the original admission threshold and the shared FIFO. -/
theorem owe_up_spec (s : ArrayLink) (item : OwedUp)
    (hs : s.owed_up_start.val < 32) (hlen : s.owed_up_len.val < 16) :
    ∃ s', fictionet_layer_link.Link.owe_up Mem s item = ok (true, s') ∧
      s'.owed_up_start = s.owed_up_start ∧
      s'.owed_up_len.val = s.owed_up_len.val + 1 ∧
      s' = { s with owed_up := s'.owed_up, owed_up_len := s'.owed_up_len } ∧
      ringElems s'.owed_up.val s'.owed_up_start.val s'.owed_up_len.val 32 =
        ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32 ++ [item] := by
  unfold fictionet_layer_link.Link.owe_up
  exact queue_up_spec s item OWED_UP hs (by simp [OWED_UP]) (by simpa [OWED_UP] using hlen)

/-- A due IPv4 row with queue space is put into cooldown and its notice is appended
before the scan continues. -/
theorem fail_due_arp_step (s : ArrayLink) (now : U64) (index : Usize) (row : Neighbour)
    (entry : s.neighbours.val[index.val]? = some row) (pending : row.kept = .Unresolved)
    (attempts : row.sent = ARP_ATTEMPTS) (elapsed : spaced row.asked now = ok true)
    (start : s.owed_up_start.val < 32) (room : s.owed_up_len.val < 32) :
    ∃ updated next,
      fictionet_layer_link.Link.fail_due_arp_loop Mem s now index =
        fictionet_layer_link.Link.fail_due_arp_loop Mem updated now next ∧
      next.val = index.val + 1 ∧
      updated = { s with
        neighbours := updated.neighbours, owed_up := updated.owed_up, owed_up_len := updated.owed_up_len } ∧
      updated.neighbours.val = s.neighbours.val.set index.val
        { row with kept := .Empty, «until» := core.num.U64.saturating_add now UNREACHABLE_MS, want := .No } ∧
      updated.owed_up_len.val = s.owed_up_len.val + 1 ∧
      ringElems updated.owed_up.val updated.owed_up_start.val updated.owed_up_len.val 32 =
        ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32 ++ [.Unreachable4 row.address] := by
  obtain ⟨indexBound, _⟩ := List.getElem?_eq_some_iff.mp entry
  have sliceBound : index.val < s.neighbours.to_slice.length := by
    simpa [Slice.length, Array.val_to_slice] using indexBound
  have length : fictionet_layer_link.Link.neighbours_len Mem s = ok 8#usize := by
    unfold fictionet_layer_link.Link.neighbours_len
    simp only [array_as_ref_eq, Std.bind_ok, ok.injEq]
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Array.val_to_slice, s.neighbours.property]
  have indexEight : index.val < 8 := by
    have size : s.neighbours.val.length = 8 := s.neighbours.property
    omega
  have atEntry : index < 8#usize := by scalar_tac
  have rowValue : (s.neighbours.val[index.val]'indexBound) = row := by
    rw [List.getElem?_eq_getElem indexBound] at entry
    exact Option.some.inj entry
  obtain ⟨read, readResult, readValue⟩ :=
    LinkStationSend.ok_of_spec (Slice.index_usize_spec s.neighbours.to_slice index sliceBound)
  have readRow : read = row := by
    exact (by simpa only [Array.val_to_slice] using readValue : read = _).trans rowValue
  obtain ⟨queued, queuedRun, -, queuedLength, queuedState, queue⟩ :=
    queue_up_spec s (.Unreachable4 row.address) 32#usize start (by decide) room
  have neighbours : queued.neighbours = s.neighbours := by
    have frame := congrArg (fun q : ArrayLink => q.neighbours) queuedState
    exact frame
  obtain ⟨⟨current, replace⟩, updateRun, updateValue, updateBack⟩ :=
    LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec s.neighbours.to_slice index sliceBound)
  have currentRow : current = row := by
    exact (by simpa only [Array.val_to_slice] using updateValue : current = _).trans rowValue
  have canAdvance : index.val + (1#usize).val ≤ Usize.max := by
    have maxEight : 8 ≤ Usize.max := by
      rw [Usize.max_def]
      rcases System.Platform.numBits_eq with bits | bits <;> simp [Usize.numBits, bits]
    change index.val + 1 ≤ Usize.max
    omega
  obtain ⟨next, add, nextValue⟩ :=
    LinkStationSend.ok_of_spec (Usize.add_spec (x := index) (y := 1#usize) canAdvance)
  let cooled : Neighbour :=
    { row with kept := .Empty, «until» := core.num.U64.saturating_add now UNREACHABLE_MS, want := .No }
  let updated : ArrayLink :=
    { queued with neighbours := arrayMutBack s.neighbours (replace cooled) }
  refine ⟨updated, next, ?_, nextValue, ?_, ?_, queuedLength, queue⟩
  · rw [fictionet_layer_link.Link.fail_due_arp_loop.eq_1, length, Std.bind_ok, ite_eq_left atEntry]
    simp only [array_as_ref_eq, Std.bind_ok, readResult, readRow, pending, attempts, elapsed,
      up_capacity_spec, queuedRun, add, ↓reduceIte, lift]
    simp only [array_as_mut_eq, Std.bind_ok]
    change ((if true = true then do
          let (current, replace) ← queued.neighbours.to_slice.index_mut_usize index
          let cooledRow := { current with
            kept := Kept.Empty, «until» := core.num.U64.saturating_add now UNREACHABLE_MS, want := Want.No }
          ok { queued with neighbours := arrayMutBack queued.neighbours (replace cooledRow) }
        else ok queued) >>= fun updatedState =>
      fictionet_layer_link.Link.fail_due_arp_loop Mem updatedState now next) = _
    rw [ite_eq_left (show true = true from rfl), neighbours, updateRun, Std.bind_ok, currentRow]
    change (ok updated >>= fun updatedState =>
      fictionet_layer_link.Link.fail_due_arp_loop Mem updatedState now next) = _
    simp only [Bind.bind, Std.bind_ok]
  · have frame := congrArg (fun q : ArrayLink => { q with neighbours := updated.neighbours }) queuedState
    exact frame
  · change (arrayMutBack s.neighbours (replace cooled)).val = _
    have value : (replace cooled).val = s.neighbours.val.set index.val cooled := by
      rw [updateBack]
      simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
    rw [arrayMutBack_val _ _ (by rw [value, List.length_set]; exact s.neighbours.property), value]

/-- One ARP failure updates its slot and appends its notice in the same step. -/
structure ArpFailureUpdate (now : U64) (index : Nat) (before after : ArrayLink) (row : Neighbour) : Prop where
  entry : before.neighbours.val[index]? = some row
  due : ArpFailureDue row now
  room : before.owed_up_len.val < 32
  fields : after = { before with
    neighbours := after.neighbours, owed_up := after.owed_up, owed_up_len := after.owed_up_len }
  neighbours : after.neighbours.val = before.neighbours.val.set index
    { row with kept := .Empty, «until» := core.num.U64.saturating_add now UNREACHABLE_MS, want := .No }
  length : after.owed_up_len.val = before.owed_up_len.val + 1
  queue : ringElems after.owed_up.val after.owed_up_start.val after.owed_up_len.val 32 =
    ringElems before.owed_up.val before.owed_up_start.val before.owed_up_len.val 32 ++ [.Unreachable4 row.address]

/-- The ARP failure scan visits rows in order, with one queued notice for each cooled row. -/
inductive ArpFailureScan (now : U64) :
    Nat → ArrayLink → ArrayLink → List U32 → Prop where
  | done (s : ArrayLink) : ArpFailureScan now 8 s s []
  | skip {index : Nat} {s final : ArrayLink} {row : Neighbour} {failed : List U32}
      (entry : s.neighbours.val[index]? = some row)
      (blocked : s.owed_up_len.val = 32 ∨ ¬ ArpFailureDue row now)
      (rest : ArpFailureScan now (index + 1) s final failed) :
      ArpFailureScan now index s final failed
  | expire {index : Nat} {s updated final : ArrayLink} {row : Neighbour} {failed : List U32}
      (step : ArpFailureUpdate now index s updated row)
      (rest : ArpFailureScan now (index + 1) updated final failed) :
      ArpFailureScan now index s final (row.address :: failed)

/-- The native scan has a complete finite trace of skipped and failed rows. -/
theorem fail_due_arp_read (s : ArrayLink) (now : U64)
    (start : s.owed_up_start.val < 32) (length : s.owed_up_len.val ≤ 32) :
    ∃ final failed, fictionet_layer_link.Link.fail_due_arp Mem s now = ok final ∧
      ArpFailureScan now 0 s final failed := by
  classical
  have count (state : ArrayLink) : fictionet_layer_link.Link.neighbours_len Mem state = ok 8#usize := by
    unfold fictionet_layer_link.Link.neighbours_len
    simp only [array_as_ref_eq, Std.bind_ok, ok.injEq]
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Array.val_to_slice, state.neighbours.property]
  have scan : ∀ (fuel : Nat) (index : Usize) (state : ArrayLink),
      8 - index.val = fuel → index.val ≤ 8 → state.owed_up_start.val < 32 → state.owed_up_len.val ≤ 32 →
      ∃ final failed, fictionet_layer_link.Link.fail_due_arp_loop Mem state now index = ok final ∧
        ArpFailureScan now index.val state final failed := by
    intro fuel
    induction fuel with
    | zero =>
      intro index state remaining upper head size
      have atEnd : ¬ index < 8#usize := by scalar_tac
      have last : index.val = 8 := by omega
      rw [fictionet_layer_link.Link.fail_due_arp_loop.eq_1, count, Std.bind_ok, ite_eq_right atEnd]
      exact ⟨state, [], rfl, by rw [last]; exact .done state⟩
    | succ fuel ih =>
      intro index state remaining upper head size
      have inArena : index.val < state.neighbours.val.length := by
        have rows : state.neighbours.val.length = 8 := state.neighbours.property
        omega
      let row := state.neighbours.val[index.val]'inArena
      have entry : state.neighbours.val[index.val]? = some row := List.getElem?_eq_getElem inArena
      by_cases blocked : state.owed_up_len.val = 32 ∨ ¬ ArpFailureDue row now
      · obtain ⟨next, nextValue, native⟩ := fail_due_arp_skip state now index row entry blocked
        obtain ⟨final, failed, run, rest⟩ := ih next state (by omega) (by omega) head size
        rw [native, run]
        exact ⟨final, failed, rfl, .skip entry blocked (by simpa only [nextValue] using rest)⟩
      · have due : ArpFailureDue row now := Classical.not_not.mp (fun notDue => blocked (Or.inr notDue))
        have room : state.owed_up_len.val < 32 := by
          have notFull : state.owed_up_len.val ≠ 32 := fun full => blocked (Or.inl full)
          omega
        obtain ⟨updated, next, native, nextValue, frame, rows, count, items⟩ :=
          fail_due_arp_step state now index row entry due.1 due.2.1 due.2.2 head room
        have updatedHead : updated.owed_up_start.val < 32 := by
          have startFrame := congrArg (fun s : ArrayLink => s.owed_up_start) frame
          rw [startFrame]
          exact head
        obtain ⟨final, failed, run, rest⟩ :=
          ih next updated (by omega) (by omega) updatedHead (by omega)
        rw [native, run]
        exact ⟨final, row.address :: failed, rfl,
          .expire ⟨entry, due, room, frame, rows, count, items⟩ (by simpa only [nextValue] using rest)⟩
  exact scan 8 0#usize s rfl (by decide) start length

/-- A live IPv4 resolution needs an upward slot until it completes. -/
def isPendingArp (row : Neighbour) : Bool :=
  match row.kept with
  | .Unresolved => true
  | _ => false

/-- A live IPv6 multicast resolution needs an upward slot until it completes. -/
def isPendingNd (row : nd.Neighbour6) : Bool :=
  (row.address != 0#u128 && decide (¬ row.failed = true)) &&
    match row.entry.reach with
    | .Incomplete => true
    | _ => false

def pendingArpCount (s : ArrayLink) : Nat := s.neighbours.val.countP isPendingArp

def pendingNdCount (s : ArrayLink) : Nat := s.nd.cache.val.countP isPendingNd

/-- Every live resolution owns room for one terminal notice in the shared ring. -/
def ResolutionCapacity (s : ArrayLink) : Prop :=
  s.owed_up_len.val + pendingArpCount s + pendingNdCount s ≤ 32

theorem pending_arp_count_le (s : ArrayLink) : pendingArpCount s ≤ 8 := by
  have h := List.countP_le_length (p := isPendingArp) (l := s.neighbours.val)
  have length : s.neighbours.val.length = 8 := s.neighbours.property
  exact Nat.le_trans h (by rw [length])

theorem pending_nd_count_le (s : ArrayLink) : pendingNdCount s ≤ 8 := by
  have h := List.countP_le_length (p := isPendingNd) (l := s.nd.cache.val)
  have length : s.nd.cache.val.length = 8 := s.nd.cache.property
  exact Nat.le_trans h (by rw [length])

theorem resolution_capacity_of_ordinary_length (s : ArrayLink) (ordinary : s.owed_up_len.val ≤ 16) :
    ResolutionCapacity s := by
  have arp := pending_arp_count_le s
  have nd := pending_nd_count_le s
  unfold ResolutionCapacity
  omega

theorem ResolutionCapacity.room_for_arp {s : ArrayLink} (cap : ResolutionCapacity s)
    {row : Neighbour} (mem : row ∈ s.neighbours.val) (pending : row.kept = .Unresolved) :
    s.owed_up_len.val < 32 := by
  have positive : 0 < pendingArpCount s :=
    List.countP_pos_iff.mpr ⟨row, mem, by simp [isPendingArp, pending]⟩
  unfold ResolutionCapacity at cap
  omega

theorem ResolutionCapacity.room_for_nd {s : ArrayLink} (cap : ResolutionCapacity s)
    {row : nd.Neighbour6} (mem : row ∈ s.nd.cache.val)
    (pending : isPendingNd row = true) :
    s.owed_up_len.val < 32 := by
  have positive : 0 < pendingNdCount s := List.countP_pos_iff.mpr ⟨row, mem, pending⟩
  unfold ResolutionCapacity at cap
  omega

theorem ResolutionCapacity.frame {s after : ArrayLink} (cap : ResolutionCapacity s)
    (arp : after.neighbours = s.neighbours) (nd : after.nd.cache = s.nd.cache)
    (len : after.owed_up_len.val ≤ s.owed_up_len.val) :
    ResolutionCapacity after := by
  unfold ResolutionCapacity pendingArpCount pendingNdCount at *
  rw [arp, nd]
  omega

private theorem countP_set_slot {α : Type} (predicate : α → Bool) (rows : List α) (index : Nat)
    (row replace : α) (read : rows[index]? = some row) :
    (rows.set index replace).countP predicate + (if predicate row then 1 else 0) =
      rows.countP predicate + (if predicate replace then 1 else 0) := by
  obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp read
  have parts : rows = rows.take index ++ rows[index] :: rows.drop (index + 1) := by
    conv_lhs => rw [← List.take_append_drop index rows, List.drop_eq_getElem_cons inside]
  have take : (rows.take index).length = index := by simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt inside)]
  have updated : rows.set index replace = rows.take index ++ replace :: rows.drop (index + 1) := by
    conv_lhs =>
      rw [parts, List.set_append, take, ite_eq_right (Nat.lt_irrefl _), Nat.sub_self, List.set_cons_zero]
  conv_lhs => rw [updated]
  conv_rhs => rw [parts]
  simp only [List.countP_append, List.countP_cons, eq]
  omega

theorem ResolutionCapacity.replace_arp {s after : ArrayLink} (cap : ResolutionCapacity s)
    {index : Nat} {row replace : Neighbour} (read : s.neighbours.val[index]? = some row)
    (arp : after.neighbours.val = s.neighbours.val.set index replace)
    (nd : after.nd.cache = s.nd.cache)
    (changeInUse : after.owed_up_len.val + (if isPendingArp replace then 1 else 0) ≤
      s.owed_up_len.val + (if isPendingArp row then 1 else 0)) :
    ResolutionCapacity after := by
  have changeInCount := countP_set_slot isPendingArp s.neighbours.val index row replace read
  unfold ResolutionCapacity pendingArpCount pendingNdCount at *
  rw [arp, nd]
  omega

theorem ResolutionCapacity.replace_nd {s after : ArrayLink} (cap : ResolutionCapacity s)
    {index : Nat} {row replace : nd.Neighbour6} (read : s.nd.cache.val[index]? = some row)
    (arp : after.neighbours = s.neighbours)
    (nd : after.nd.cache.val = s.nd.cache.val.set index replace)
    (changeInUse : after.owed_up_len.val + (if isPendingNd replace then 1 else 0) ≤
      s.owed_up_len.val + (if isPendingNd row then 1 else 0)) :
    ResolutionCapacity after := by
  have changeInCount := countP_set_slot isPendingNd s.nd.cache.val index row replace read
  unfold ResolutionCapacity pendingArpCount pendingNdCount at *
  rw [arp, nd]
  omega

/-- ARP transfers one outstanding resolution's reservation to the queued notice. -/
theorem ArpFailureUpdate.preserves_capacity {s after : ArrayLink} {now : U64}
    {index : Nat} {row : Neighbour} (run : ArpFailureUpdate now index s after row)
    (cap : ResolutionCapacity s) :
    ResolutionCapacity after := by
  have cache : after.nd.cache = s.nd.cache := by conv_lhs => rw [run.fields]
  refine cap.replace_arp run.entry run.neighbours cache ?_
  simp [isPendingArp, run.due.1, run.length]

theorem ArpFailureScan.preserves_capacity {s final : ArrayLink} {now : U64}
    {index : Nat} {failed : List U32} (scan : ArpFailureScan now index s final failed)
    (cap : ResolutionCapacity s) :
    ResolutionCapacity final := by
  induction scan with
  | done => exact cap
  | skip _ _ _ rest => exact rest cap
  | expire step _ rest => exact rest (step.preserves_capacity cap)

private theorem count_resolution_slots {Row : Type} (pending : Row → Bool)
    (scan : Slice Row → Usize → Usize → Result Usize)
    (unroll : ∀ sl tally index,
      scan sl tally index = if index < sl.len then do
        let row ← sl.index_usize index
        let total ← if pending row then tally + 1#usize else ok tally
        let next ← index + 1#usize
        scan sl total next
      else ok tally)
    (sl : Slice Row) (length : sl.val.length = 8) :
    ∀ fuel (index tally : Usize), 8 - index.val = fuel → tally.val ≤ index.val →
      index.val ≤ 8 →
      ∃ result, scan sl tally index = ok result ∧
        result.val = tally.val + (sl.val.drop index.val).countP pending := by
  have slots : sl.len = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Slice.length, length]
  intro fuel
  induction fuel with
  | zero =>
    intro index tally remaining counted atMost
    have atEnd : ¬ index < sl.len := by rw [slots]; scalar_tac
    rw [unroll, ite_eq_right atEnd]
    have empty : sl.val.drop index.val = [] := List.drop_eq_nil_of_le (by omega)
    exact ⟨tally, rfl, by rw [empty]; rfl⟩
  | succ fuel ih =>
    intro index tally remaining counted atMost
    have within : index.val < sl.val.length := by omega
    have atRow : index < sl.len := by rw [slots]; scalar_tac
    rw [unroll, ite_eq_left atRow]
    obtain ⟨row, read, value⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec sl index (by simpa [Slice.length] using within))
    rw [read, Std.bind_ok]
    have drop : sl.val.drop index.val = row :: sl.val.drop (index.val + 1) := by
      rw [List.drop_eq_getElem_cons within, value]
    obtain ⟨next, advance, nextVal⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
    change next.val = index.val + 1 at nextVal
    cases matchPending : pending row with
    | false =>
      rw [ite_eq_right Bool.false_ne_true, Std.bind_ok, advance, Std.bind_ok]
      obtain ⟨total, run, totalVal⟩ := ih next tally (by omega) (by omega) (by omega)
      refine ⟨total, run, ?_⟩
      simp [drop, matchPending, totalVal, nextVal]
    | true =>
      rw [ite_eq_left rfl]
      obtain ⟨incremented, step, incrementedVal⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := tally) (y := 1#usize) (by scalar_tac))
      change incremented.val = tally.val + 1 at incrementedVal
      rw [step, Std.bind_ok, advance, Std.bind_ok]
      obtain ⟨total, run, totalVal⟩ := ih next incremented (by omega) (by omega) (by omega)
      refine ⟨total, run, ?_⟩
      simp only [drop, matchPending, List.countP_cons, ite_true, totalVal, nextVal, incrementedVal]
      omega

private theorem count_arp_resolutions (s : ArrayLink) :
    ∃ count, Link.has_resolution_credit_loop0 s.neighbours.to_slice 0#usize 0#usize = ok count ∧
      count.val = pendingArpCount s := by
  have unroll (sl : Slice Neighbour) (tally index : Usize) :
      Link.has_resolution_credit_loop0 sl tally index = if index < sl.len then do
        let row ← sl.index_usize index
        let total ← if isPendingArp row then tally + 1#usize else ok tally
        let next ← index + 1#usize
        Link.has_resolution_credit_loop0 sl total next
      else ok tally := by
    rw [Link.has_resolution_credit_loop0.eq_1]
    split
    · congr 1
      funext row
      cases kind : row.kept <;> simp [isPendingArp, kind, Std.bind_ok]
    · rfl
  obtain ⟨total, run, val⟩ := count_resolution_slots isPendingArp _ unroll s.neighbours.to_slice
    (by rw [Array.val_to_slice]; exact s.neighbours.property) 8 0#usize 0#usize (by decide)
      (by decide) (by decide)
  exact ⟨total, run, by simpa [pendingArpCount, Array.val_to_slice] using val⟩

private theorem count_nd_resolutions (s : ArrayLink) :
    ∃ count, Link.has_resolution_credit_loop1 s.nd.cache.to_slice 0#usize 0#usize = ok count ∧
      count.val = pendingNdCount s := by
  have unroll (sl : Slice nd.Neighbour6) (tally index : Usize) :
      Link.has_resolution_credit_loop1 sl tally index = if index < sl.len then do
        let row ← sl.index_usize index
        let total ← if isPendingNd row then tally + 1#usize else ok tally
        let next ← index + 1#usize
        Link.has_resolution_credit_loop1 sl total next
      else ok tally := by
    rw [Link.has_resolution_credit_loop1.eq_1]
    split
    · congr 1
      funext row
      cases kind : row.entry.reach <;> simp [isPendingNd, kind, Std.bind_ok]
    · rfl
  obtain ⟨total, run, val⟩ := count_resolution_slots isPendingNd _ unroll s.nd.cache.to_slice
    (by rw [Array.val_to_slice]; exact s.nd.cache.property) 8 0#usize 0#usize (by decide)
      (by decide) (by decide)
  exact ⟨total, run, by simpa [pendingNdCount, Array.val_to_slice] using val⟩

/-- Native admission checks both live resolutions and all unread reports. -/
theorem has_resolution_credit_spec (s : ArrayLink) (ipv6 : Bool)
    (width : s.owed_up_len.val ≤ 32) :
    Link.has_resolution_credit Mem s ipv6 = ok (decide (
      (ipv6 = true ∨ pendingArpCount s < 15) ∧
      pendingArpCount s + pendingNdCount s < 16 ∧
      s.owed_up_len.val + pendingArpCount s + pendingNdCount s < 32)) := by
  obtain ⟨arp, arpRun, arpVal⟩ := count_arp_resolutions s
  obtain ⟨nd, ndRun, ndVal⟩ := count_nd_resolutions s
  have arpBound := pending_arp_count_le s
  have ndBound := pending_nd_count_le s
  obtain ⟨sum, sumRun, sumVal⟩ := LinkStationSend.ok_of_spec
    (Usize.add_spec (x := arp) (y := nd) (by scalar_tac))
  obtain ⟨used, usedRun, usedVal⟩ := LinkStationSend.ok_of_spec
    (Usize.add_spec (x := s.owed_up_len) (y := sum) (by scalar_tac))
  obtain ⟨arpMax, arpMaxRun, arpMaxVal⟩ := LinkStationSend.ok_of_spec
    (Usize.sub_spec (x := 16#usize) (y := 1#usize) (by scalar_tac))
  have arpLimit : (arp < arpMax) ↔ pendingArpCount s < 15 := by
    change arp.val < arpMax.val ↔ pendingArpCount s < 15
    scalar_tac
  have liveLimit : (sum < 16#usize) ↔ pendingArpCount s + pendingNdCount s < 16 := by
    change sum.val < (16#usize).val ↔ _
    scalar_tac
  have physicalLimit :
      (used < 32#usize) ↔ s.owed_up_len.val + pendingArpCount s + pendingNdCount s < 32 := by
    change used.val < (32#usize).val ↔ _
    scalar_tac
  unfold Link.has_resolution_credit
  simp only [mem_nb_ref, mem_cache_ref, array_as_ref_eq, Std.bind_ok, arpRun, ndRun, sumRun,
    resolution_notices_spec, arpMaxRun, usedRun, up_capacity_spec]
  cases ipv6 <;> simp [arpLimit, liveLimit, physicalLimit]
  all_goals split <;> simp_all
  all_goals split <;> simp_all

theorem pending_arp_count_lt_of_available_slot {s : ArrayLink} {row : Neighbour}
    (member : row ∈ s.neighbours.val) (notPending : isPendingArp row = false) :
    pendingArpCount s < 8 := by
  have length : s.neighbours.val.length = 8 := s.neighbours.property
  apply Nat.lt_of_lt_of_le (List.countP_lt_length_iff.mpr ⟨row, member, by simp [notPending]⟩)
  rw [length]

theorem pending_nd_count_lt_of_available_slot {s : ArrayLink} {row : nd.Neighbour6}
    (member : row ∈ s.nd.cache.val) (notPending : isPendingNd row = false) :
    pendingNdCount s < 8 := by
  have length : s.nd.cache.val.length = 8 := s.nd.cache.property
  apply Nat.lt_of_lt_of_le (List.countP_lt_length_iff.mpr ⟨row, member, by simp [notPending]⟩)
  rw [length]

/-- When a default table has a slot for a new resolution, denial of its
reservation implies unread upward work will wake the driver. -/
theorem denied_resolution_has_upward_work {s : ArrayLink} {ipv6 : Bool}
    (width : s.owed_up_len.val ≤ 32)
    (available : if ipv6 then pendingNdCount s < 8 else pendingArpCount s < 8)
    (denied : Link.has_resolution_credit Mem s ipv6 = ok false) :
    0 < s.owed_up_len.val := by
  have arp := pending_arp_count_le s
  have nd := pending_nd_count_le s
  rw [has_resolution_credit_spec s ipv6 width, ok.injEq, decide_eq_false_iff_not] at denied
  by_contra noWork
  apply denied
  cases ipv6 <;> simp_all <;> omega

/-- Once the native admission guard succeeds, a single new live row can
use its reservation without displacing any previously admitted report. -/
theorem ResolutionCapacity.admitted {s after : ArrayLink} {ipv6 : Bool}
    (width : s.owed_up_len.val ≤ 32)
    (guard : Link.has_resolution_credit Mem s ipv6 = ok true)
    (sameLength : after.owed_up_len = s.owed_up_len)
    (oneNew : pendingArpCount after + pendingNdCount after ≤
      pendingArpCount s + pendingNdCount s + 1) :
    ResolutionCapacity after := by
  rw [has_resolution_credit_spec s ipv6 width, ok.injEq, decide_eq_true_eq] at guard
  unfold ResolutionCapacity
  rw [sameLength]
  have available := guard.2.2
  omega

/-! ## Conversions between translated interface types and `Link.Calls` -/

/-- `SendRefusal` translated to `StackBoundary.SendRefusal`. -/
def readSendRefusal : fictionet_interface_datagrams.SendRefusal → StackBoundary.SendRefusal
  | .Arguments => .arguments
  | .NoRoute => .noRoute
  | .TooLarge => .tooLarge
  | .LocalNetwork => .localNetwork

/-- `Address` to its wire octets. -/
def readAddress : fictionet_core.addresses.Address → _root_.Link.Bytes
  | .V4 a => a.val.map _root_.Link.ofWire
  | .V6 a => a.val.map _root_.Link.ofWire

/-- `LinkCast` to `StackBoundary.LinkCast`. -/
def readCast : fictionet_interface_packets.LinkCast → StackBoundary.LinkCast
  | .Unicast => .unicast
  | .Multicast => .multicast
  | .Broadcast => .broadcast

/-- `LinkFailure` to `StackBoundary.LinkFailure`. -/
def readLinkFailure (f : fictionet_interface_packets.LinkFailure) : StackBoundary.LinkFailure where
  ipv6 := match f.destination with | .V4 _ => false | .V6 _ => true
  source := readAddress f.source
  destination := readAddress f.destination
  tos := f.tos.val
  nextHop := readAddress f.next_hop

/-- `IpInput` to `StackBoundary.IpInput`. -/
def readIpInput :
    fictionet_interface_packets.IpInput (Slice U8) → StackBoundary.IpInput _root_.Link.Bytes
  | .Ipv4 b c => .ipv4 (b.val.map _root_.Link.ofWire) (readCast c)
  | .Ipv6 b m => .ipv6 (b.val.map _root_.Link.ofWire) m
  | .Failure f => .failure (readLinkFailure f)

/-- `AddressReport` to `StackBoundary.AddressReport`. -/
def readAddressReport : fictionet_interface_packets.AddressReport → StackBoundary.AddressReport
  | .Assigned a => .assigned (bytes16 a)
  | .Duplicate a d => .duplicate (bytes16 a) d
  | .Preferred a => .preferred (bytes16 a)
  | .Deprecated a => .deprecated (bytes16 a)
  | .Invalid a => .invalid (bytes16 a)

/-- `LinkParameters` to `StackBoundary.LinkParameters`. -/
def readParameters (p : fictionet_interface_packets.LinkParameters) : StackBoundary.LinkParameters :=
  ⟨p.link_mtu.val, p.cur_hop_limit.val⟩

/-- `ToIp` to `Link.Calls.Up`. -/
def readToIp : fictionet_interface_packets.ToIp (Slice U8) → _root_.Link.Calls.Up
  | .Packet i => .ip (readIpInput i)
  | .Address r => .report (readAddressReport r)
  | .Parameters p => .parameters (readParameters p)
  | .Unreachable u => .unreachable (readAddress u.next_hop)

/-- `OwedUp` to `Link.Calls.Up`. -/
def readOwedUp : OwedUp → _root_.Link.Calls.Up
  | .Address r => .report (readAddressReport r)
  | .Parameters p => .parameters (readParameters p)
  | .Unreachable h => .unreachable (bytes16 h)
  | .Unreachable4 h => .unreachable (bytes4 h)

/-- The native notice represented by one queued item. -/
def queuedNotice : OwedUp → fictionet_interface_packets.ToIp (Slice U8)
  | .Address report => .Address report
  | .Parameters parameters => .Parameters parameters
  | .Unreachable hop => .Unreachable
      { next_hop := .V6 (core.num.U128.to_be_bytes hop), packet := EMPTY_PACKET.to_slice }
  | .Unreachable4 hop => .Unreachable
      { next_hop := .V4 (core.num.U32.to_be_bytes hop), packet := EMPTY_PACKET.to_slice }

theorem read_queuedNotice (item : OwedUp) : readToIp (queuedNotice item) = readOwedUp item := by
  cases item with
  | Address _ | Parameters _ => rfl
  | Unreachable hop =>
    simp only [queuedNotice, readToIp, readOwedUp, readAddress, bytes16]
    rw [CodecMeaning.u128_to_be_bytes]
  | Unreachable4 hop =>
    simp only [queuedNotice, readToIp, readOwedUp, readAddress, bytes4]
    rw [CodecMeaning.u32_to_be_bytes]

/-- With both timer families still pending, a nonempty pull emits its
current head and changes only the clock and upward FIFO cursor. -/
theorem pull_queued_notice_before_due (s : ArrayLink) (now : U64) (item : OwedUp)
    (head : Std.Array.index_usize s.owed_up s.owed_up_start = ok item)
    (nonempty : 0 < s.owed_up_len.val)
    (start : s.owed_up_start.val < 32)
    (ndQuiet : max (min now.val (U64.max - 1)) s.now.val < s.due.val)
    (arpQuiet : max (min now.val (U64.max - 1)) s.now.val < s.arp_due.val) :
    ∃ nextStart nextLength,
      Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        Mem s now = ok (.Up (queuedNotice item),
          { s with now := if callNow now > s.now then callNow now else s.now
                   owed_up_start := nextStart, owed_up_len := nextLength }) ∧
      nextStart.val = (s.owed_up_start.val + 1) % 32 ∧ nextLength.val + 1 = s.owed_up_len.val := by
  let t : U64 := if callNow now > s.now then callNow now else s.now
  have time : t.val = max (min now.val (U64.max - 1)) s.now.val := by
    dsimp only [t]; rw [advance_now_val]; omega
  have ndNotDue : ¬ t ≥ s.due := by
    change ¬ s.due.val ≤ t.val
    rw [time]; omega
  have arpNotDue : ¬ t ≥ s.arp_due := by
    change ¬ s.arp_due.val ≤ t.val
    rw [time]; omega
  have hasHead : s.owed_up_len ≠ 0#usize := by
    intro zero; rw [zero] at nonempty; scalar_tac
  obtain ⟨nextStart, advance, advanceVal⟩ := after_spec s.owed_up_start 32#usize start (by scalar_tac)
  obtain ⟨nextLength, shorten, shortenVal⟩ := LinkStationSend.ok_of_spec
    (Usize.sub_spec (x := s.owed_up_len) (y := 1#usize) (by scalar_tac))
  refine ⟨nextStart, nextLength, ?_, ?_, by scalar_tac⟩
  swap
  · exact advanceVal
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
  simp only [hasHead, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  unfold Link.pull_owed
  rw [advance_spec, Std.bind_ok]
  dsimp only
  rw [ite_eq_right ndNotDue, Std.bind_ok]
  dsimp only
  rw [ite_eq_right arpNotDue, Std.bind_ok]
  have empty : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice U8)) EMPTY_PACKET () = ok EMPTY_PACKET.to_slice := rfl
  cases item <;> simp [hasHead, head, up_capacity_spec, advance, shorten, empty, queuedNotice, lift, Std.bind_ok]

/-- `Address4Request` to `StackBoundary.Address4Request`. -/
def readAddress4Request : fictionet_interface_packets.Address4Request → StackBoundary.Address4Request
  | .Install a => .install (bytes4 a)
  | .Withdraw a => .withdraw (bytes4 a)

/-- `AddressRequest` to `StackBoundary.AddressRequest`. -/
def readAddressRequest : fictionet_interface_packets.AddressRequest → StackBoundary.AddressRequest
  | .Install a anycast pref val =>
      .install (bytes16 a) anycast (pref.map (·.val)) (val.map (·.val))
  | .Withdraw a => .withdraw (bytes16 a)

/-- `Confirm` to `StackBoundary.Confirm`. -/
def readConfirm (c : fictionet_interface_packets.Confirm) : StackBoundary.Confirm :=
  ⟨bytes16 c.neighbor⟩

/-- `LinkCall` to `Link.Calls.Above`. -/
def readLinkCall : fictionet_interface_packets.LinkCall → _root_.Link.Calls.Above
  | .Address4 r => .address4 (readAddress4Request r)
  | .Address r => .request (readAddressRequest r)
  | .Confirm c => .confirm (readConfirm c)
  | .Report a => .queryReport (bytes16 a)
  | .Parameters => .queryParameters

/-- `LinkAnswer` to `Link.Calls.Up`. -/
def readLinkAnswer : fictionet_interface_packets.LinkAnswer → _root_.Link.Calls.Up
  | .Done => .answerDone
  | .Reported r => .answerReport (some (readAddressReport r))
  | .Unreported => .answerReport none
  | .Parameters p => .answerParameters (readParameters p)

/-- The `Reading` for `Link`. -/
def linkReading :
    Machines.Reading _root_.Link.Calls.Below _root_.Link.Calls.Up _root_.Link.Calls.Above
      _root_.Link.Calls.Down
      (Machines.Calls.Took (fictionet_interface_frames.Wire (Slice U8))
        fictionet_interface_datagrams.SendRefusal)
      (Machines.Calls.Told (fictionet_interface_packets.ToIp (Slice U8))
        fictionet_interface_packets.LinkAnswer fictionet_interface_datagrams.SendRefusal)
      (Machines.Calls.Asked (fictionet_interface_packets.Frame U32)
        fictionet_interface_packets.Taken fictionet_interface_packets.LinkCall)
      (Machines.Calls.Item fictionet_interface_frames.Device fictionet_interface_frames.Device) where
  below _ t := match t with
    | .record w => .frame (w.bytes.val.map _root_.Link.ofWire)
    | .never f => .deviceRefused (readSendRefusal f)
  above _ a := match a with
    | .unit rq body => .send ⟨readAddress rq.next_hop, body.map _root_.Link.ofWire, rq.tos.val⟩
    | .request rq => .sendRequest (readAddress rq.next_hop) rq.bytes.val
    | .refusal _ => .taken
    | .call q => readLinkCall q
  up t u := match t with
    | .record x => u = readToIp x
    | .answer a => u = readLinkAnswer a
    | .never f => u = .sendRefused (readSendRefusal f)
  down d o := match d with
    | .unit _ body => o = .frame (body.map _root_.Link.ofWire)
    | .request _ => o = .deviceRequest
    | .refusal _ => False

/-- `LinkLayerState.linkReading` is equal to the shared `core/verification`
reading `_root_.Link.Calls.linkReading`. -/
theorem linkReading_eq_core : linkReading = _root_.Link.Calls.linkReading := by
  unfold linkReading _root_.Link.Calls.linkReading
  congr 1
  · funext _ a
    cases a with
    | unit rq _ => cases rq.next_hop <;> rfl
    | request rq => cases rq.next_hop <;> rfl
    | refusal _ => rfl
    | call q =>
      cases q with
      | Address4 r => cases r <;> rfl
      | Address r => cases r <;> rfl
      | Confirm _ | Report _ | Parameters => rfl
  · funext t u
    cases t with
    | record x =>
      cases x with
      | Packet i =>
        cases i with
        | Ipv4 _ c => cases c <;> rfl
        | Ipv6 _ _ => rfl
        | Failure fl => cases fl.source <;> cases fl.destination <;> cases fl.next_hop <;> rfl
      | Address r => cases r <;> rfl
      | Parameters _ => rfl
      | Unreachable un => cases un.next_hop <;> rfl
    | answer a =>
      cases a with
      | Done | Unreported | Parameters _ => rfl
      | Reported r => cases r <;> rfl
    | never f => cases f <;> rfl

/-- The API of `ArrayLink`: admits every `LinkCall` unconditionally. -/
def linkApi : Machines.Calls.Api ArrayLink fictionet_interface_packets.LinkCall
    fictionet_interface_packets.LinkAnswer where
  call s now q := fictionet_layer_link.Link.call Mem s now q
  admits _ _ := True

/-- The `Link.Calls.Config` for an Ethernet link with MAC `address` and initial
`ReachableTime` `reachable`. -/
def linkCfg (address : Std.Array U8 6#usize)
    (individual : _root_.Link.Eth.isGroup (macOf address) = false) (reachable : Nat) :
    _root_.Link.Calls.Config where
  station :=
    { st := ⟨_root_.Link.Arp.hrdEthernet, address.val.map _root_.Link.ofWire, []⟩
      recog := ⟨macOf address, individual, _root_.Link.Eth.isGroup, fun _ g => g, false⟩
      timeout := KEEP_MS.val
      flushes := ⟨by simp, by simp [KEEP_MS]⟩ }
  vars₀ := ⟨1500, 0, 30000, reachable, 1000⟩
  transmits := 1
  loopback := false
  maxRtrAdvInterval := 600
  minRtrAdvInterval := 198
  timerSlack := 1000
  bareIp := false
  maxAddrs4 := some 4
  maxAddrs6 := some 4
  maxOwedUp := some 16
  maxResolutionOwedUp := some 32
  supportsLifetimes := false

/-- `linkCfg` agrees with the shared `linkLayerConfig` when the MAC is
individual and `sample_from` returns `rm`. -/
theorem linkCfg_eq_linkLayerConfig (address : Std.Array U8 6#usize) (seed : U64)
    (individual : _root_.Link.Eth.isGroup (macOf address) = false)
    (rm st' : U64)
    (hsam : nd.sample_from (seed ||| 1#u64) nd.REACHABLE_TIME_MS = ok (rm, st')) :
    linkCfg address individual rm.val =
      _root_.Link.Calls.linkLayerConfig address seed false nd.sample_from KEEP_MS nd.REACHABLE_TIME_MS := by
  have hmac : _root_.Link.Calls.linkMacOrDefault address = macOf address :=
    _root_.Link.Calls.linkMacOrDefault_eq_of_individual address individual
  have hkeep : max 1 KEEP_MS.val = KEEP_MS.val := by simp [KEEP_MS]
  unfold linkCfg _root_.Link.Calls.linkLayerConfig
  simp only [hsam, Result.match, Bool.false_eq_true, ↓reduceIte, hkeep]
  congr 1
  congr 1
  have hrec : ∀ (m : _root_.Link.Eth.Mac) (hm : _root_.Link.Eth.isGroup m = false),
      macOf address = m →
      ({ station := macOf address, station_individual := individual, active := _root_.Link.Eth.isGroup,
         active_group := fun _ g => g, promiscuous := false } : _root_.Link.Eth.Recognition) =
      { station := m, station_individual := hm, active := _root_.Link.Eth.isGroup,
        active_group := fun _ g => g, promiscuous := false } := fun _ _ h => by subst h; rfl
  exact hrec _ _ hmac.symm

/-! ## Helper views on `nd` types -/

/-- `nd.Reach` to `Link.Nd.Host.Reach`. -/
def readReach : nd.Reach → _root_.Link.Nd.Host.Reach
  | .Incomplete => .incomplete
  | .Reachable => .reachable
  | .Stale => .stale
  | .Delay => .delay
  | .Probe => .probe

/-- `nd.Entry` to `Link.Nd.Host.Entry`. -/
def readEntry (en : nd.Entry) : _root_.Link.Nd.Host.Entry where
  reach := readReach en.reach
  linkAddr := match en.reach with | .Incomplete => none | _ => some (macOf en.link)
  isRouter := match en.router with | .No => false | .Yes => true

/-- `nd.Solicit` (non-Nothing) to `Link.Nd.Host.Action`. -/
def readSolicit : nd.Solicit → Option _root_.Link.Nd.Host.Action
  | .Nothing => none
  | .Multicast => some .multicastNs
  | .Unicast => some .unicastNs

/-- Active deadline saturating below `U64.max`. -/
def activeAt (n : Nat) : Nat := min n (U64.max - 1)

/-- Whether an `Owed` entry is an ARP reply matching `o : Station.Owed`. -/
def ArpOwedRel (mac : _root_.Link.Bytes) (a : ArpOut) (o : _root_.Link.Station.Owed) : Prop :=
  a.operation = 2#u16 ∧
  o.st.hrd = 1 ∧
  o.st.hw = mac ∧
  o.reply.toHw = a.target_link.val.map _root_.Link.ofWire ∧
  o.reply.packet =
    ⟨1, 0x0800, 2, mac, bytes4 a.sender, a.target_link.val.map _root_.Link.ofWire, bytes4 a.target⟩ ∧
  _root_.Link.Arp.WellFormed o.request ∧
  _root_.Link.Arp.receive o.st o.chk o.before o.request = (o.after, some o.reply)

/-- Whether an `Owed` entry is an ND NA matching `sol : Link.Calls.Solicited`. -/
def NdNaRel (c : _root_.Link.Calls.Config) (q : _root_.Link.Calls.State) (mac : Std.Array U8 6#usize)
    (out : ndwire.NdOut) (sol : _root_.Link.Calls.Solicited) : Prop :=
  let anyc := q.nd.own.any fun o => o.address == sol.target && o.anycast
  let rep := _root_.Link.Nd.Host.naReply false (macOf mac) sol.ip.src sol.ip.dst sol.target anyc false true
  sol.received ≤ q.arp.clock ∧
  (∃ target : U128, ip6Of target = sol.target ∧
    out.header = .NeighborAdvertisement rep.router rep.solicited rep.override target ∧
    out.source = target) ∧
  ip6Of out.destination = rep.destination ∧
  (out.option = if rep.tlla.isSome then .Target else .Nothing) ∧
  (match out.target_link with
   | .Known =>
       if _root_.Link.Nd.isMulticast rep.destination then
         macOf out.to = _root_.Link.Nd.multicastMac rep.destination
       else
         ∀ en, q.nd.cache rep.destination = some en → en.reach ≠ .incomplete →
           en.linkAddr = some (macOf out.to)
   | .Resolve =>
       _root_.Link.Nd.isMulticast rep.destination = false ∧
       (q.nd.cache rep.destination).all (·.reach == .incomplete) = true) ∧
  (if anyc then ∃ t : U64, out.anycast_at = .At t ∧ t.val = sol.received
   else out.anycast_at = .Never) ∧
  q.nd.assigned sol.target = true ∧
  _root_.Link.Nd.isMulticast sol.target = false ∧
  _root_.Link.Nd.isUnspecified sol.target = false ∧
  _root_.Link.Nd.isLoopback sol.ip.src = false ∧
  _root_.Link.Nd.isMulticast sol.ip.src = false ∧
  _root_.Link.byteAt sol.icmp 0 = _root_.Link.Nd.Kind.neighborSolicitation.type ∧
  _root_.Link.Nd.commonBroken .neighborSolicitation sol.ip sol.icmp = [] ∧
  _root_.Link.Nd.ip6At sol.icmp 8 = sol.target

/-- Number of active (`Incomplete`, `Delay`, or `Probe`) Neighbor Cache entries. -/
def activeCount (cache : List nd.Neighbour6) : Nat :=
  cache.countP fun n => n.address != 0#u128 && !n.failed && match n.entry.reach with
    | .Incomplete | .Delay | .Probe => true
    | _ => false

/-- What the `send6` step is taken from (`q1`), seen from the state `q` before `sending6`'s
pre-events, for the next hop `hop` at time `t`: the host variables and `ipv6Disabled`
are those of `q`; a cached next hop stays cached with its link address, and is
`INCOMPLETE` only if it was; and no `REACHABLE` next hop is older than ReachableTime (RFC 4861
section 7.3.3: its timer has run first). -/
def Sending6Pre (q q1 : _root_.Link.Calls.State) (hop : _root_.Link.Nd.Ip6) (t : Nat) : Prop :=
  q1.nd.vars = q.nd.vars ∧ q1.nd.ipv6Disabled = q.nd.ipv6Disabled ∧
  (∀ e, q.nd.cache hop = some e → ∃ e', q1.nd.cache hop = some e' ∧ e'.linkAddr = e.linkAddr ∧
    (e'.reach = .incomplete ↔ e.reach = .incomplete)) ∧
  (∀ e', q1.nd.cache hop = some e' → e'.reach = .reachable →
    t < q1.nd.since hop + q1.nd.vars.reachableTime)

/-- Extract ARP items from `owed` ring. -/
def owedArps (l : List Owed) : List ArpOut :=
  l.filterMap fun | .Arp a => some a | .Nd _ => none

/-- Extract ND items from `owed` ring. -/
def owedNds (l : List Owed) : List ndwire.NdOut :=
  l.filterMap fun | .Arp _ => none | .Nd m => some m

/-- Number of queued ND items awaiting Neighbor Cache resolution (`TargetLink.Resolve`). -/
def unresolvedCount (l : List Owed) : Nat :=
  l.countP fun
    | .Arp _ => false
    | .Nd out => match out.target_link with | .Resolve => true | .Known => false

/-- Expected deadline for a Neighbor Cache entry. -/
def cacheDeadline (ndState : ArrayNd) (n : nd.Neighbour6) : Nat :=
  match n.entry.reach with
  | .Reachable => activeAt (n.since.val + ndState.reachable_ms.val)
  | .Delay => activeAt (n.since.val + 5000)
  | .Incomplete | .Probe =>
      match n.want_ns with
      | .Nothing => activeAt (n.since.val + ndState.retrans_ms.val)
      | _ => U64.max
  | .Stale => U64.max

/-- `RetransTimer` `retrans` after the last refused solicitation of `o` (zero
when none). -/
def ownRetryAt (o : nd.Own) (retrans : U64) : Nat :=
  match o.refused with
  | .Never => 0
  | .At t => t.val + retrans.val

/-- The deadline `discovery.dad_deadline` gives a tentative address. -/
def dadDeadlineVal (o : nd.Own) (retrans_ms : U64) : Nat :=
  match o.refused with
  | .At t => activeAt (t.val + retrans_ms.val)
  | .Never => if o.dad.sent.val = 0 then o.deadline.val else activeAt (o.last.val + retrans_ms.val)

/-- The `When` ready time in `Nat`. -/
def whenReady (w : When) (d : Nat) : Nat :=
  match w with
  | .Never => 0
  | .At t => min U64.max (t.val + d)

/-- The hold-back start of the RFC model (`Station.State.heldBack`) a
`When` stands for. -/
def heldOf : When → Option Nat
  | .Never => none
  | .At u => some u.val

/-- `unheld_since` is at or before `now` and is the model's hold-back start
`heldBack`. -/
def UnheldRel (w : When) (now : Nat) (heldBack : Option Nat) : Prop :=
  (∀ u : U64, w = .At u → u.val ≤ now) ∧ heldBack = heldOf w

/-- The later of two `When`s. -/
def whenMax : When → When → When
  | .Never, y => y
  | x, .Never => x
  | .At x, .At y => if x.val ≥ y.val then .At x else .At y

/-- A neighbor no cache place holds stays so after one place is set to an
entry that is not for it. -/
theorem uncached_set {c : List nd.Neighbour6} {a : _root_.Link.Nd.Ip6} {i : Nat}
    {n' : nd.Neighbour6} (h : ∀ n ∈ c, n.address ≠ 0#u128 → ip6Of n.address ≠ a)
    (hn' : n'.address ≠ 0#u128 → ip6Of n'.address ≠ a) :
    ∀ n ∈ c.set i n', n.address ≠ 0#u128 → ip6Of n.address ≠ a := by
  intro n hn hnz
  rcases List.mem_or_eq_of_mem_set hn with hm | rfl
  · exact h n hm hnz
  · exact hn' hnz

/-- An element of a list with place `i` set to `x` is `x` or an element of the
list with place `i` set to anything else. -/
theorem mem_set_swap {α : Type _} {c : List α} {i : Nat} {x y n : α} (h : n ∈ c.set i x) :
    n = x ∨ n ∈ c.set i y := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  by_cases hij : i = j
  · subst hij; left; exact List.getElem_set_self ..
  · right
    have hj' : j < (c.set i y).length := by simpa using hj
    have e1 : (c.set i x)[j]'hj = c[j]'(by simpa using hj) := List.getElem_set_ne hij _
    have e2 : (c.set i y)[j]'hj' = c[j]'(by simpa using hj) := List.getElem_set_ne hij _
    rw [e1, ← e2]; exact List.getElem_mem hj'

/-- In a cache whose places hold distinct neighbors, the neighbor of place `p`
is held by no place once `p` is set to an entry that is not for it. -/
theorem uncached_of_replaced {c : List nd.Neighbour6} {p : Nat} {nb0 n' : nd.Neighbour6}
    (hlen : c.length = 8) (hget : c[p]? = some nb0) (hnz0 : nb0.address ≠ 0#u128)
    (hnodup : ∀ i j, i < 8 → j < 8 → i ≠ j → ∀ n1 n2, c[i]? = some n1 → c[j]? = some n2 →
      n1.address ≠ 0#u128 → n2.address ≠ 0#u128 → n1.address ≠ n2.address)
    (hn' : n'.address ≠ 0#u128 → ip6Of n'.address ≠ ip6Of nb0.address) :
    ∀ n ∈ c.set p n', n.address ≠ 0#u128 → ip6Of n.address ≠ ip6Of nb0.address := by
  intro n hn hnz
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
  have hj8 : j < 8 := by rw [List.length_set, hlen] at hj; exact hj
  obtain ⟨hp, -⟩ := List.getElem?_eq_some_iff.mp hget
  by_cases hjp : j = p
  · subst hjp; rw [List.getElem_set_self] at hnz ⊢; exact hn' hnz
  · rw [List.getElem_set_ne (Ne.symm hjp)] at hnz ⊢
    intro e
    exact hnodup j p hj8 (hlen ▸ hp) hjp _ _ (List.getElem?_eq_getElem (by rw [hlen]; exact hj8)) hget hnz hnz0
      (ip6Of_inj e)

/-- Expected earliest ND due time for `s`. -/
def dueBound (s : ArrayLink) : Prop :=
  s.due.val ≤ s.nd.solicit_at.val ∧
  (∀ i < s.nd.own_len.val, ∀ o, s.nd.own.val[i]? = some o → o.state = .Tentative →
    s.due.val ≤ o.deadline.val) ∧
  (∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 →
    s.due.val ≤ n.deadline.val ∧
    (n.want_ns ≠ .Nothing →
      s.due.val ≤ activeAt (whenReady n.ns_spaced_from s.nd.retrans_ms.val))) ∧
  (∀ r ∈ s.nd.routers.val, r.address ≠ 0#u128 → s.due.val ≤ r.until.val)

/-! ## The full state invariant `StateInv` -/

/-- The recorded current-round attempts cover the native counter and end at
the time stored in the row. An observed previous cooldown predates that attempt. -/
def ArpFailureAttemptHistory (q : _root_.Link.Calls.State) (row : Neighbour) : Prop :=
  let target := bytes4 row.address
  let since : Nat := ((q.failed4.find? fun entry => entry.1 == target).map Prod.snd).getD 0
  let attempts := (q.arp.asked.filter fun (entry : _root_.Link.Bytes × Nat) => decide (entry.1 = target ∧ since ≤ entry.2)).map Prod.snd
  ∃ last : U64, row.asked = .At last ∧ attempts.getLast? = some last.val ∧
    row.sent.val ≤ attempts.length ∧
    (∀ expiry, (target, expiry) ∈ q.failed4 → expiry ≤ last.val)

/-- The model records each cache row's failure deadline while it is live.
Elapsed deadlines need no physical row once the native timer removes it. -/
def NdCooldownInv (cache : List nd.Neighbour6) (clock : Nat) (model : _root_.Link.Calls.NdState) : Prop :=
  ∀ (address : U128), address ≠ 0#u128 → ∀ deadline : Nat, clock < deadline →
    (model.failedUntil (ip6Of address) = some deadline ↔
      ∃ row ∈ cache, row.address = address ∧ row.failed = true ∧ row.deadline.val = deadline)

theorem NdCooldownInv.later {cache : List nd.Neighbour6} {before after : Nat}
    {model : _root_.Link.Calls.NdState} (h : NdCooldownInv cache before model)
    (hle : before ≤ after) : NdCooldownInv cache after model :=
  fun address valid deadline fresh => h address valid deadline (Nat.lt_of_le_of_lt hle fresh)

/-- Updating one native row changes the logical deadline only for the selected
address. A cache victim with a different address has no live failure to lose. -/
theorem NdCooldownInv.update {cache : List nd.Neighbour6} {clock : Nat}
    {model before : _root_.Link.Calls.NdState} {slot : Nat} {old next : nd.Neighbour6}
    {key : U128} {expiry : Option Nat} (inv : NdCooldownInv cache clock before)
    (hslot : cache[slot]? = some old)
    (hselect : ∀ i row, cache[i]? = some row → row.address = key → i = slot)
    (hkeepOld : old.address ≠ 0#u128 → old.address ≠ key → old.failed = true → old.deadline.val ≤ clock)
    (hkeepNew : next.address ≠ 0#u128 → next.address ≠ key → next.failed = true → next.deadline.val ≤ clock)
    (hmodel : ∀ a : U128, model.failedUntil (ip6Of a) =
      if a = key then expiry else before.failedUntil (ip6Of a))
    (hkey : ∀ d, clock < d →
      (expiry = some d ↔ next.address = key ∧ next.failed = true ∧ next.deadline.val = d)) :
    NdCooldownInv (cache.set slot next) clock model := by
  obtain ⟨hbound, hold⟩ := List.getElem?_eq_some_iff.mp hslot
  intro address valid deadline hclock
  rw [hmodel]
  by_cases haddress : address = key
  · subst address
    rw [ite_eq_left rfl, hkey deadline hclock]
    constructor
    · exact fun h => ⟨next, List.mem_set hbound next, h⟩
    · rintro ⟨row, hrow, hrAddress, hrFailed, hrDeadline⟩
      obtain ⟨i, hi, hread⟩ := List.getElem_of_mem hrow
      by_cases hsame : i = slot
      · subst i
        rw [List.getElem_set_self] at hread
        subst row
        exact ⟨hrAddress, hrFailed, hrDeadline⟩
      · have hiOld : i < cache.length := by simpa using hi
        rw [List.getElem_set_ne (Ne.symm hsame)] at hread
        exact (hsame (hselect i row (List.getElem?_eq_some_iff.mpr ⟨hiOld, hread⟩) hrAddress)).elim
  · rw [ite_eq_right haddress, inv address valid deadline hclock]
    constructor
    · rintro ⟨row, hrow, hrAddress, hrFailed, hrDeadline⟩
      obtain ⟨i, hi, hread⟩ := List.getElem_of_mem hrow
      have hne : i ≠ slot := by
        intro hiSlot
        subst i
        rw [hold] at hread
        subst row
        have hle := hkeepOld (hrAddress ▸ valid) (fun heq => haddress (hrAddress.symm.trans heq)) hrFailed
        omega
      have hiNew : i < (cache.set slot next).length := by simpa using hi
      have hmem := List.getElem_mem (l := cache.set slot next) (n := i) hiNew
      rw [List.getElem_set_ne (Ne.symm hne), hread] at hmem
      exact ⟨row, hmem, hrAddress, hrFailed, hrDeadline⟩
    · rintro ⟨row, hrow, hrAddress, hrFailed, hrDeadline⟩
      obtain ⟨i, hi, hread⟩ := List.getElem_of_mem hrow
      by_cases hsame : i = slot
      · subst i
        rw [List.getElem_set_self] at hread
        subst row
        have hle := hkeepNew (hrAddress ▸ valid) (fun heq => haddress (hrAddress.symm.trans heq)) hrFailed
        omega
      · have hiOld : i < cache.length := by simpa using hi
        have hmem := List.getElem_mem (l := cache) (n := i) hiOld
        rw [List.getElem_set_ne (Ne.symm hsame)] at hread
        rw [hread] at hmem
        exact ⟨row, hmem, hrAddress, hrFailed, hrDeadline⟩

/-- A physical write preserves the deadline view when neither the old nor
new row has a live failure. This includes removal at the expiry time. -/
theorem NdCooldownInv.writeWithoutFailure {cache : List nd.Neighbour6} {clock : Nat}
    {model before : _root_.Link.Calls.NdState} {slot : Nat} {old next : nd.Neighbour6}
    (inv : NdCooldownInv cache clock before) (hslot : cache[slot]? = some old)
    (hOld : old.address ≠ 0#u128 → old.failed = true → old.deadline.val ≤ clock)
    (hNew : next.address ≠ 0#u128 → next.failed = true → next.deadline.val ≤ clock)
    (hmodel : model.failedUntil = before.failedUntil) :
    NdCooldownInv (cache.set slot next) clock model := by
  obtain ⟨_, hold⟩ := List.getElem?_eq_some_iff.mp hslot
  intro address valid deadline hclock
  rw [hmodel, inv address valid deadline hclock]
  constructor
  · rintro ⟨row, hrow, ha, hf, hd⟩
    obtain ⟨i, hi, hread⟩ := List.getElem_of_mem hrow
    have hne : i ≠ slot := by
      intro eq
      subst i
      rw [hold] at hread
      subst row
      have := hOld (ha ▸ valid) hf
      omega
    have hiNew : i < (cache.set slot next).length := by simpa using hi
    have member := List.getElem_mem (l := cache.set slot next) (n := i) hiNew
    rw [List.getElem_set_ne (Ne.symm hne), hread] at member
    exact ⟨row, member, ha, hf, hd⟩
  · rintro ⟨row, member, ha, hf, hd⟩
    rcases List.mem_or_eq_of_mem_set member with hOldMember | heq
    · exact ⟨row, hOldMember, ha, hf, hd⟩
    · subst row
      have := hNew (ha ▸ valid) hf
      omega

/-- A receive can clear a previously recorded deadline even if the native
cache had already removed that row. -/
theorem NdCooldownInv.clearWithoutFailure {cache : List nd.Neighbour6} {clock : Nat}
    {model before : _root_.Link.Calls.NdState} {key : U128}
    (inv : NdCooldownInv cache clock before)
    (hAbsent : ∀ row ∈ cache, row.address ≠ 0#u128 → row.address = key → row.failed = true → row.deadline.val ≤ clock)
    (hmodel : ∀ a : U128, model.failedUntil (ip6Of a) =
      if a = key then none else before.failedUntil (ip6Of a)) :
    NdCooldownInv cache clock model := by
  intro address valid deadline hclock
  rw [hmodel]
  by_cases hs : address = key
  · subst address
    rw [ite_eq_left rfl]
    constructor
    · intro impossible; cases impossible
    · rintro ⟨row, member, address, failed, time⟩
      have := hAbsent row member (address ▸ valid) address failed
      omega
  · rw [ite_eq_right hs]
    exact inv address valid deadline hclock

/-- Complete state invariant relating `s : ArrayLink` and `q : Link.Calls.State`. -/
structure StateInv (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) : Prop where
  -- 1. Static configuration
  medium : s.medium = .Ethernet
  station_hrd : c.station.st.hrd = 1
  station_hw : c.station.st.hw = s.address.val.map _root_.Link.ofWire
  station_mac : c.station.recog.station = macOf s.address
  station_active : c.station.recog.active = _root_.Link.Eth.isGroup
  station_promisc : c.station.recog.promiscuous = false
  station_timeout : c.station.timeout = s.keep_ms.val
  station_broadcasts : ArpBroadcastsAgree s c.station
  keep_ms_eq : s.keep_ms = KEEP_MS
  transmits_eq : c.transmits = s.nd.dad_transmits.val
  dad_one : s.nd.dad_transmits = 1#u8
  loopback_c : c.loopback = false
  loopback_s : s.nd.loopback = .No
  timerSlack_eq : c.timerSlack = 1000
  bareIp_false : c.bareIp = false
  maxAddrs4_eq : c.maxAddrs4 = some 4
  maxAddrs6_eq : c.maxAddrs6 = some 4
  maxOwedUp_eq : c.maxOwedUp = some 16
  maxResolutionOwedUp_eq : c.resolutionOwedUp = some 32
  supportsLifetimes_eq : c.supportsLifetimes = false
  -- 2. Clock
  clock_eq : q.arp.clock = s.now.val
  -- 3. IPv4 addresses
  addrs4_len : s.addresses_len.val ≤ 4
  addrs4_nodup : (s.addresses.val.take s.addresses_len.val).Nodup
  addrs4_eq : q.addrs4 =
    (s.addresses.val.take s.addresses_len.val).map (fun a => (0x0800, bytes4 a))
  -- 4. ARP cache & spacing
  nb_nodup : ∀ i j, i < 8 → j < 8 → i ≠ j →
    ∀ n1 n2, s.neighbours.val[i]? = some n1 → s.neighbours.val[j]? = some n2 →
      n1.kept ≠ .Empty → n2.kept ≠ .Empty → n1.address ≠ n2.address
  nb_resolved_in_table : ∀ n ∈ s.neighbours.val, n.kept = .Resolved → s.now.val < n.until.val →
    ∃ t, (⟨0x0800, bytes4 n.address, n.link.val.map _root_.Link.ofWire⟩, t) ∈ q.arp.table ∧
      n.until.val = min U64.max (t + s.keep_ms.val)
  table_in_nb : ∀ ea ∈ q.arp.table, s.now.val < ea.2 + s.keep_ms.val →
    (∃ n ∈ s.neighbours.val, n.kept = .Resolved ∧
      ea.1 = ⟨0x0800, bytes4 n.address, n.link.val.map _root_.Link.ofWire⟩ ∧
      ea.2 + s.keep_ms.val ≤ U64.max ∧
      n.until.val = ea.2 + s.keep_ms.val) ∨
    (∃ u : U64, s.unheld_since = .At u)
  table_pro : ∀ ea ∈ q.arp.table, ea.1.pro = 0x0800 ∧ ea.1.spa.length = 4 ∧ ea.1.sha.length = 6 ∧
    ea.2 ≤ s.now.val
  table_nodup : (q.arp.table.map (fun ea => ea.1.spa)).Nodup
  asked_bound : ∀ p ∈ q.arp.asked,
    (∃ n ∈ s.neighbours.val, n.kept ≠ .Empty ∧ bytes4 n.address = p.1 ∧
      ∃ a : U64, n.asked = .At a ∧ p.2 ≤ a.val) ∨
    p.2 + 1000 ≤ s.now.val
  asked_spacing : ∀ target, _root_.Link.Arp.RequestSpacing ((q.arp.asked.filter (·.1 = target)).map (·.2))
  nb_asked_le : ∀ n ∈ s.neighbours.val, ∀ a : U64, n.asked = .At a → a.val ≤ s.now.val
  unheld_le : UnheldRel s.unheld_since s.now.val q.arp.heldBack
  arp_due_bound : s.addresses_len.val > 0 →
    ∀ n ∈ s.neighbours.val, n.kept = .Unresolved → n.want = .Yes →
      s.arp_due.val ≤ activeAt (max (whenReady n.asked 1000) (whenReady s.unheld_since s.keep_ms.val))
  nb_want_unicast : ∀ n ∈ s.neighbours.val, n.kept = .Unresolved → n.want = .Yes →
    n.address ≠ core.num.U32.MAX ∧ n.address.val / 2 ^ 28 ≠ 14
  nb_arp_unresolved_wanted : ∀ row ∈ s.neighbours.val, row.kept = .Unresolved → row.want = .Yes
  nb_arp_attempts : ∀ row ∈ s.neighbours.val, row.kept = .Unresolved →
    row.sent.val ≤ 3 ∧ (0 < row.sent.val → row.want = .Yes ∧ ArpFailureAttemptHistory q row)
  nb_arp_waiting : ∀ row ∈ s.neighbours.val, row.kept = .Unresolved →
    (∀ expiry, (bytes4 row.address, expiry) ∈ q.failed4 → expiry ≤ s.now.val) ∧
    (0 < row.sent.val → ∀ entry ∈ q.arp.table, entry.1.spa = bytes4 row.address →
      entry.2 + s.keep_ms.val ≤ s.now.val)
  nb_arp_cooldown : ∀ (address : U32) (expiry : Nat), s.now.val < expiry →
    ((bytes4 address, expiry) ∈ q.failed4 ↔
      ∃ row ∈ s.neighbours.val, row.kept = .Empty ∧ row.address = address ∧ row.until.val = expiry)
  -- 5. Owed frames ring
  owed_start_lt : s.owed_start.val < 8
  owed_len_le : s.owed_len.val ≤ 8
  owed_arp_rel : List.Forall₂ (ArpOwedRel (s.address.val.map _root_.Link.ofWire))
    (owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) q.arp.owed
  owed_nd_rel : ∃ dropped live,
    q.nd.owedNa.Perm (dropped ++ live) ∧
    (∀ x ∈ dropped, q.nd.missedDeadline = true ∨
      ((q.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
        (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
          (q.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
        x.received + 1000 < s.now.val)) ∧
    List.Forall₂ (NdNaRel c q s.address)
      (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) live
  -- 6. Owed-up ring
  owed_up_start_lt : s.owed_up_start.val < 32
  owed_up_len_le : s.owed_up_len.val ≤ 32
  owed_up_eq : q.nd.owedUp =
    (ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32).map readOwedUp
  -- 7. ND own addresses & DAD
  ipv6_enabled : q.nd.ipv6Disabled = false
  own_len_le : s.nd.own_len.val ≤ 4
  own_nonzero : ∀ i < s.nd.own_len.val, ∀ o, s.nd.own.val[i]? = some o →
    o.address ≠ 0#u128 ∧ o.address ≠ 1#u128 ∧ o.address.val / 2 ^ 120 ≠ 0xff
  own_nodup : ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address).Nodup
  own_eq : q.nd.own =
    (s.nd.own.val.take s.nd.own_len.val).filterMap fun o =>
      match o.state with
      | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, o.dad.received.val⟩, none, none⟩
      | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
      | .Duplicate => none
  dups_mem : ∀ a : _root_.Link.Nd.Ip6, (∃ d, (a, d) ∈ q.dups) ↔
    ∃ o ∈ s.nd.own.val.take s.nd.own_len.val, o.state = .Duplicate ∧ ip6Of o.address = a
  dups_false : ∀ p ∈ q.dups, p.2 = false
  own_dad_inv : ∀ i < s.nd.own_len.val, ∀ o, s.nd.own.val[i]? = some o → o.state = .Tentative →
    o.dad.sent.val ≤ 1 ∧
    o.dad.received = 0#u32 ∧
    q.nd.started (ip6Of o.address) ≤ s.now.val ∧
    (o.dad.sent.val = 0 → q.nd.dadTimes (ip6Of o.address) = [] ∧
      o.deadline.val = activeAt (max (q.nd.started (ip6Of o.address))
        (ownRetryAt o s.nd.retrans_ms))) ∧
    (o.dad.sent.val = 1 →
      q.nd.dadTimes (ip6Of o.address) = [o.last.val] ∧
      o.last.val ≤ s.now.val ∧
      o.deadline.val = activeAt (o.last.val + s.nd.retrans_ms.val))
  own_refused_inv : ∀ i < s.nd.own_len.val, ∀ o, s.nd.own.val[i]? = some o →
    o.state = .Tentative →
    q.nd.dadRefused (ip6Of o.address) =
      (match o.refused with | .Never => none | .At t => some t.val) ∧
    (∀ t : U64, o.refused = .At t →
      o.dad.sent.val = 0 ∧ q.nd.started (ip6Of o.address) ≤ t.val ∧ t.val ≤ s.now.val)
  -- 8. ND Neighbor Cache & NsSpacing
  active_count_lt : activeCount s.nd.cache.val < 8
  cache_nodup : ∀ i j, i < 8 → j < 8 → i ≠ j →
    ∀ n1 n2, s.nd.cache.val[i]? = some n1 → s.nd.cache.val[j]? = some n2 →
      n1.address ≠ 0#u128 → n2.address ≠ 0#u128 → n1.address ≠ n2.address
  cache_nonmcast : ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 → n.address.val / 2 ^ 120 ≠ 0xff
  cache_eq : ∀ a : _root_.Link.Nd.Ip6,
    q.nd.cache a =
      (s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind
        (fun n => if n.failed then none else some (readEntry n.entry))
  cache_fields : ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 →
    (n.failed = false → n.since.val = q.nd.since (ip6Of n.address)) ∧
    n.since.val ≤ s.now.val ∧
    (n.failed = false → n.sent.val = q.nd.sent (ip6Of n.address)) ∧
    n.sent.val ≤ 3 ∧
    (n.want_ns = .Unicast → n.entry.reach ≠ .Incomplete) ∧
    (n.want_ns = .Multicast → n.entry.reach = .Incomplete) ∧
    (n.want_ns ≠ .Nothing → n.sent.val < 3 ∧ (n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe)) ∧
    ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Delay ∨ n.entry.reach = .Probe) → n.address ≠ 1#u128) ∧
    (n.failed = false → n.deadline.val = cacheDeadline s.nd n) ∧
    (∀ t : U64, n.ns_spaced_from = .At t → t.val ≤ s.now.val)
  /-- A row whose address resolution failed (hidden from the cache view while
  its cooldown runs) was INCOMPLETE with no solicitation owed. -/
  cache_failed : ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 → n.failed = true →
    n.entry.reach = .Incomplete ∧ n.want_ns = .Nothing ∧ n.deadline.val < U64.max
  nd_cooldown : NdCooldownInv s.nd.cache.val s.now.val q.nd
  owedNs_perm : q.nd.owedNs.Perm
    (s.nd.cache.val.filterMap fun n =>
      if n.address == 0#u128 then none
      else (readSolicit n.want_ns).map (ip6Of n.address, ·))
  /-- Every solicitation to `a` went no later than the time `a`'s next one is
  spaced from: its entry's `ns_spaced_from` while it has one, else `ns_unheld`
  (where a new entry for `a` starts). -/
  nsTimes_bound : ∀ a t, t ∈ q.nd.nsTimes a →
    (∃ n ∈ s.nd.cache.val, n.address ≠ 0#u128 ∧ ip6Of n.address = a ∧
      ∃ l : U64, n.ns_spaced_from = .At l ∧ t ≤ l.val) ∨
    ((∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 → ip6Of n.address ≠ a) ∧
      ∃ u : U64, s.nd.ns_unheld = .At u ∧ t ≤ u.val)
  ns_unheld_le : ∀ u : U64, s.nd.ns_unheld = .At u → u.val ≤ s.now.val
  /-- An entry's solicitations are spaced from a time no later than its
  timer's start, so each one is due within RetransTimer of `since`. -/
  cache_spaced_le_since : ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 →
    ∀ l : U64, n.ns_spaced_from = .At l → l.val ≤ n.since.val
  retransChangedAt_le : q.nd.retransChangedAt ≤ s.now.val
  -- 9. ND Default Router List
  routers_nodup : ∀ i j, i < 2 → j < 2 → i ≠ j →
    ∀ r1 r2, s.nd.routers.val[i]? = some r1 → s.nd.routers.val[j]? = some r2 →
      r1.address ≠ 0#u128 → r2.address ≠ 0#u128 → r1.address ≠ r2.address
  routers_eq : ∀ a : _root_.Link.Nd.Ip6,
    q.nd.routers a =
      (s.nd.routers.val.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = a))).map
        (fun r => r.since.val + r.lifetime_ms.val)
  routers_fields : ∀ r ∈ s.nd.routers.val, r.address ≠ 0#u128 →
    r.since.val ≤ s.now.val ∧ r.until.val = activeAt (r.since.val + r.lifetime_ms.val)
  -- 10. ND Destination Cache
  dests_nodup : ∀ i j, i < 8 → j < 8 → i ≠ j →
    ∀ d1 d2, s.nd.dests.val[i]? = some d1 → s.nd.dests.val[j]? = some d2 →
      d1.destination ≠ 0#u128 → d2.destination ≠ 0#u128 → d1.destination ≠ d2.destination
  dests_nonmcast : ∀ d ∈ s.nd.dests.val, d.destination ≠ 0#u128 →
    d.destination.val / 2 ^ 120 ≠ 0xff ∧ d.hop ≠ 0#u128 ∧ d.hop.val / 2 ^ 120 ≠ 0xff
  dest_next_lt : s.nd.dest_next.val < 8
  dests_eq : ∀ a : _root_.Link.Nd.Ip6,
    q.nd.dest a =
      (s.nd.dests.val.find? (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = a))).map
        (fun d => ip6Of d.hop)
  -- 11. ND Variables
  vars_eq : q.nd.vars =
    ⟨s.nd.link_mtu.val, s.nd.cur_hop_limit.val, s.nd.base_reachable_ms.val,
     s.nd.reachable_ms.val, s.nd.retrans_ms.val⟩
  mtu_bounds : 1280 ≤ s.nd.link_mtu.val ∧ s.nd.link_mtu.val ≤ 1500
  retrans_bounds : 0 < s.nd.retrans_ms.val ∧ s.nd.retrans_ms.val ≤ U32.max
  reachable_bounds : 0 < s.nd.reachable_ms.val ∧ s.nd.base_reachable_ms.val ≤ U32.max ∧
    _root_.Link.Nd.Host.ReachableTimeOk s.nd.base_reachable_ms.val s.nd.reachable_ms.val
  -- 12. ND Enabled & RS
  enabled_eq : q.nd.enabled = match s.nd.enabled with | .No => none | .Yes => some s.nd.enabled_at.val
  enabled_inv : (s.nd.enabled = .No → s.nd.solicitations = 0#u8) ∧
    (s.nd.enabled = .Yes → s.nd.enabled_at.val ≤ s.now.val ∧ 1 ≤ s.nd.rs_delay.val ∧ s.nd.rs_delay.val ≤ 1000)
  rs_len : q.nd.rs.length = s.nd.solicitations.val ∧ s.nd.solicitations.val ≤ 3 ∧
    (∀ a ∈ q.nd.ras, a ≤ s.now.val)
  rs_last : (s.nd.solicitations = 0#u8 → s.nd.last_rs = .Never) ∧
    (s.nd.solicitations ≠ 0#u8 → ∃ l : U64, s.nd.last_rs = .At l ∧ l.val ≤ s.now.val ∧
      ∀ t ∈ q.nd.rs, t ≤ l.val)
  rs_solicit_at : s.nd.solicit_at ≠ core.num.U64.MAX →
    s.nd.enabled = .Yes ∧
    _root_.Link.Nd.Host.RsTimes s.nd.enabled_at.val q.nd.rs q.nd.ras ∧
    (∀ a ∈ q.nd.ras, a < s.nd.enabled_at.val + s.nd.rs_delay.val) ∧
    (∀ a ∈ q.nd.ras, ∀ t ∈ q.nd.rs, ¬ t ≤ a)
  -- 13. Due lower bound
  due_bound : dueBound s

/-- The raw cache and RFC state agree about a live IPv6 failure cooldown. -/
theorem StateInv.nd_coolingDown_iff {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (address : U128) (nonzero : address ≠ 0#u128) :
    q.nd.CoolingDown (ip6Of address) s.now.val ↔
      ∃ row ∈ s.nd.cache.val, row.address = address ∧ row.failed = true ∧ s.now.val < row.deadline.val := by
  constructor
  · rintro ⟨expiry, recorded, live⟩
    obtain ⟨row, member, same, failed, time⟩ := (inv.nd_cooldown address nonzero expiry live).mp recorded
    exact ⟨row, member, same, failed, by rwa [time]⟩
  · rintro ⟨row, member, same, failed, live⟩
    exact ⟨row.deadline.val, (inv.nd_cooldown address nonzero _ live).mpr ⟨row, member, same, failed, rfl⟩, live⟩

/-- The native neighbor table and RFC record agree about the live cooldown on an IPv4 next hop. -/
theorem StateInv.arp_coolingDown_iff {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (address : U32) :
    q.ArpCoolingDown (bytes4 address) ↔ ∃ row ∈ s.neighbours.val,
      row.kept = .Empty ∧ row.address = address ∧ s.now.val < row.until.val := by
  constructor
  · rintro ⟨expiry, prior, active⟩
    rw [inv.clock_eq] at active
    obtain ⟨row, member, empty, same, time⟩ := (inv.nb_arp_cooldown address expiry active).mp prior
    exact ⟨row, member, empty, same, by rwa [time]⟩
  · rintro ⟨row, member, empty, same, active⟩
    exact ⟨row.until.val, (inv.nb_arp_cooldown address _ active).mpr ⟨row, member, empty, same, rfl⟩,
      by simpa only [inv.clock_eq] using active⟩

/-- Replacing a row that carries no live cooldown preserves the failure lookup
when the replacement itself carries no live cooldown. -/
theorem StateInv.arp_cooldown_set {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (index : Nat) (replacement : Neighbour)
    (oldNoCooldown : ∀ row, s.neighbours.val[index]? = some row → row.kept = .Empty →
      row.until.val ≤ s.now.val)
    (newNoCooldown : replacement.kept = .Empty → replacement.until.val ≤ s.now.val)
    (address : U32) (expiry : Nat) (active : s.now.val < expiry) :
    (bytes4 address, expiry) ∈ q.failed4 ↔
      ∃ row ∈ s.neighbours.val.set index replacement,
        row.kept = .Empty ∧ row.address = address ∧ row.until.val = expiry := by
  constructor
  · intro recorded
    obtain ⟨row, member, empty, same, date⟩ := (inv.nb_arp_cooldown address expiry active).mp recorded
    obtain ⟨j, inside, found⟩ := List.getElem_of_mem member
    have read : s.neighbours.val[j]? = some row := List.getElem?_eq_some_iff.mpr ⟨inside, found⟩
    have other : j ≠ index := by
      intro sameIndex
      subst j
      have stale := oldNoCooldown row read empty
      omega
    have stillThere : (s.neighbours.val.set index replacement)[j]? = some row := by
      rwa [List.getElem?_set_ne (Ne.symm other)]
    exact ⟨row, List.mem_of_getElem? stillThere, empty, same, date⟩
  · rintro ⟨row, member, empty, same, date⟩
    rcases List.mem_or_eq_of_mem_set member with old | rfl
    · exact (inv.nb_arp_cooldown address expiry active).mpr ⟨row, old, empty, same, date⟩
    · have stale := newNoCooldown empty
      omega

/-- Two different places of the interface's addresses hold different
addresses. -/
theorem StateInv.own_addr_ne {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) {i j : Nat}
    (hi : i < s.nd.own_len.val) (hj : j < s.nd.own_len.val) (hij : i ≠ j) {x y : nd.Own}
    (hx : s.nd.own.val[i]? = some x) (hy : s.nd.own.val[j]? = some y) : x.address ≠ y.address := by
  intro e
  have h4 : s.nd.own.val.length = 4 := s.nd.own.property
  have hle := inv.own_len_le
  have hx' : s.nd.own.val[i]'(by omega) = x := by
    rw [List.getElem?_eq_getElem (by omega)] at hx; exact Option.some.inj hx
  have hy' : s.nd.own.val[j]'(by omega) = y := by
    rw [List.getElem?_eq_getElem (by omega)] at hy; exact Option.some.inj hy
  have hlen : ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address).length =
      s.nd.own_len.val := by simp; omega
  apply hij
  exact (List.Nodup.getElem_inj_iff inv.own_nodup (i := i) (j := j) (hi := by omega)
    (hj := by omega)).mp (by simp only [List.getElem_map, List.getElem_take, hx', hy', e])

/-- A tentative address's deadline is the one `discovery.dad_deadline` gives
it with the current `RetransTimer`. -/
theorem StateInv.own_deadline {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) {i : Nat} (hi : i < s.nd.own_len.val)
    {o : nd.Own} (ho : s.nd.own.val[i]? = some o) (ht : o.state = .Tentative) :
    o.deadline.val = dadDeadlineVal o s.nd.retrans_ms := by
  have hd := inv.own_dad_inv i hi o ho ht
  have hr := inv.own_refused_inv i hi o ho ht
  have hle1 : o.dad.sent.val ≤ 1 := hd.1
  unfold dadDeadlineVal
  cases href : o.refused with
  | At t =>
    obtain ⟨h0, hst, -⟩ := hr.2 t href
    rw [(hd.2.2.2.1 h0).2]
    simp only [ownRetryAt, href]
    congr 1
    exact Nat.max_eq_right (by omega)
  | Never =>
    by_cases h0 : o.dad.sent.val = 0
    · simp only [h0, ↓reduceIte]
    · have h1 : o.dad.sent.val = 1 := by omega
      simp only [h0, ↓reduceIte]
      exact (hd.2.2.2.2 h1).2.2

/-- What the reading's retry time of a tentative address is in the Rust
state. -/
theorem StateInv.dadRetryAt_eq {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) {i : Nat} (hi : i < s.nd.own_len.val)
    {o : nd.Own} (ho : s.nd.own.val[i]? = some o) (ht : o.state = .Tentative) :
    q.nd.dadRetryAt (ip6Of o.address) = ownRetryAt o s.nd.retrans_ms := by
  have hr := (inv.own_refused_inv i hi o ho ht).1
  have hrt : q.nd.vars.retransTimer = s.nd.retrans_ms.val := by rw [inv.vars_eq]
  unfold _root_.Link.Calls.NdState.dadRetryAt ownRetryAt
  rw [hr]
  cases o.refused <;> simp [hrt]

/-- The layer relation `Rel` for `MeetsRfc`. -/
def LinkRel (c : _root_.Link.Calls.Config) (s : ArrayLink) (l : List _root_.Link.Calls.Ev)
    (h : List (Machines.Calls.Ev (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken
      fictionet_interface_frames.Device
      fictionet_interface_frames.Device
      fictionet_interface_packets.LinkCall
      fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal)) : Prop :=
  ∃ q : _root_.Link.Calls.State,
    Machines.Rfc.Runs (fun q₀ => q₀ = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q ∧
    Machines.Calls.Kept (_root_.Link.Calls.rfc c) linkReading l h ∧
    StateInv c s q

/-! ## `draw_from`, `sample_from`, and `Link.new` -/

theorem draw_from_spec (seed most : U64) :
    ∃ r seed', nd.draw_from seed most = ok (r, seed') ∧ r.val ≤ most.val := by
  have sp : nd.draw_from seed most ⦃ p => p.1.val ≤ most.val ⦄ := by
    unfold nd.draw_from
    step as ⟨i, _⟩
    step as ⟨x, _⟩
    step as ⟨i1, _⟩
    step as ⟨x1, _⟩
    step as ⟨i2, _⟩
    step as ⟨x2, _⟩
    split
    · rename_i hmax
      rw [hmax, u64_max_val]
      have := x2.hBounds; have := u64_max_nat; simp [UScalarTy.numBits] at *; omega
    · rename_i hne
      have hnv : most.val ≠ U64.max := fun e => hne (UScalar.eq_of_val_eq (by rw [e, u64_max_val]))
      have hlt : most.val < U64.max := by
        have := most.hBounds; have := u64_max_nat; simp [UScalarTy.numBits] at *
        omega
      step as ⟨i3, hi3⟩
      step as ⟨x3, hx3⟩
      have hmod : x2.val % i3.val < i3.val := Nat.mod_lt _ (by omega)
      omega
  obtain ⟨⟨r, seed'⟩, h, hv⟩ := LinkStationSend.ok_of_spec sp
  exact ⟨r, seed', h, hv⟩

theorem sample_from_spec (seed base : U64) (hb : base.val ≤ U32.max) :
    ∃ sample seed', nd.sample_from seed base = ok (sample, seed') ∧
      _root_.Link.Nd.Host.ReachableTimeOk base.val sample.val := by
  have sp : nd.sample_from seed base ⦃ p => _root_.Link.Nd.Host.ReachableTimeOk base.val p.1.val ⦄ := by
    unfold nd.sample_from
    obtain ⟨least, hleast, hlb1, hlb2⟩ := LinkStationSend.ok_of_spec
      (core.num.U64.div_ceil.spec_bounds base 2#u64 (by decide))
    simp only [hleast, bind_tc_ok, Std.bind_ok]
    step as ⟨i, hi⟩
    simp only [lift, bind_tc_ok, Std.bind_ok]
    have h2 : (2#u64).val = 2 := rfl
    rw [h2] at hlb1 hlb2
    have hu64 := u64_max_nat
    have hu32 : U32.max = 4294967295 := by
      simp [U32.max, U32.rMax, U32.numBits, UScalar.max, UScalar.size, UScalarTy.numBits]
    have hmost : (core.num.U64.saturating_add i base).val = i.val + base.val := by
      have h := u64_saturating_add_val i base
      omega
    step as ⟨i1, hi1⟩
    obtain ⟨i2, seed1, hdraw, hdle⟩ := draw_from_spec seed i1
    simp only [hdraw, bind_tc_ok, Std.bind_ok]
    step as ⟨i3, hi3⟩
    unfold _root_.Link.Nd.Host.ReachableTimeOk
    omega
  obtain ⟨⟨sample, seed'⟩, h, hv⟩ := LinkStationSend.ok_of_spec sp
  exact ⟨sample, seed', h, hv⟩

theorem own_clone_eq (v : nd.Own) : nd.Own.Insts.CoreCloneClone.clone v ⦃ fun v' => v' = v ⦄ := by
  simp [nd.Own.Insts.CoreCloneClone, nd.Own.Insts.CoreCloneClone.clone,
    nd.OwnState.Insts.CoreCloneClone.clone, nd.Dad.Insts.CoreCloneClone.clone]

theorem nb6_clone_eq (v : nd.Neighbour6) :
    nd.Neighbour6.Insts.CoreCloneClone.clone v ⦃ fun v' => v' = v ⦄ := by
  simp [nd.Neighbour6.Insts.CoreCloneClone, nd.Neighbour6.Insts.CoreCloneClone.clone,
    nd.Entry.Insts.CoreCloneClone.clone, nd.Reach.Insts.CoreCloneClone.clone,
    nd.IsRouter.Insts.CoreCloneClone.clone, nd.Solicit.Insts.CoreCloneClone.clone,
    When.Insts.CoreCloneClone.clone]

theorem router6_clone_eq (v : nd.Router6) :
    nd.Router6.Insts.CoreCloneClone.clone v ⦃ fun v' => v' = v ⦄ := by
  simp [nd.Router6.Insts.CoreCloneClone, nd.Router6.Insts.CoreCloneClone.clone]

theorem nb_clone_eq (v : Neighbour) :
    Neighbour.Insts.CoreCloneClone.clone v ⦃ fun v' => v' = v ⦄ := by
  simp [Neighbour.Insts.CoreCloneClone, Neighbour.Insts.CoreCloneClone.clone,
    Kept.Insts.CoreCloneClone.clone, Want.Insts.CoreCloneClone.clone,
    When.Insts.CoreCloneClone.clone]

/-- Helper: when the Ethernet MAC check in `Link.new` passes (`(address[0] &&& 1#u8) = 0#u8`),
`macOf address` is an individual MAC (`isGroup = false`). -/
theorem individual_of_and_one_zero (address : Std.Array U8 6#usize)
    (h0 : (address.val.getD 0 0#u8 &&& 1#u8) = 0#u8) :
    _root_.Link.Eth.isGroup (macOf address) = false := by
  unfold _root_.Link.Eth.isGroup macOf
  have hv : (address.val.getD 0 0#u8 &&& 1#u8).val = 0 := by rw [h0]; rfl
  have hand : (address.val.getD 0 0#u8 &&& 1#u8).val = (address.val.getD 0 0#u8).val &&& 1 := rfl
  have hmod : (address.val.getD 0 0#u8).val % 2 = 0 := by
    rw [← Nat.and_one_is_mod, ← hand]; exact hv
  have hget : (Vector.ofFn fun i : Fin 6 => _root_.Link.ofWire (address.val.getD i.val 0#u8))[0] =
      _root_.Link.ofWire (address.val.getD 0 0#u8) := by simp
  rw [hget]
  have hto : (_root_.Link.ofWire (address.val.getD 0 0#u8)).toNat = (address.val.getD 0 0#u8).val := by
    simp [_root_.Link.ofWire]
  rw [hto, hmod]; decide

/-- Extracting `individual`, `ReachableTimeOk`, `solicit_at = U64.MAX`,
`reachable_ms = rm`, and `LinkRel` directly from a successful Ethernet
`Link.new`. -/
theorem new_ok_refines_eth (config : memory.Config) (arenas : ArrayArenas)
    (address : Std.Array U8 6#usize) (seed : U64) (s₀ : ArrayLink)
    (hnew : fictionet_layer_link.Link.new Mem config arenas .Ethernet address seed = ok (some s₀)) :
    ∃ (individual : _root_.Link.Eth.isGroup (macOf address) = false),
      _root_.Link.Nd.Host.ReachableTimeOk 30000 s₀.nd.reachable_ms.val ∧
      s₀.nd.solicit_at = core.num.U64.MAX ∧
      (∀ rm st', nd.sample_from (seed ||| 1#u64) nd.REACHABLE_TIME_MS = ok (rm, st') →
        s₀.nd.reachable_ms = rm) ∧
      LinkRel (linkCfg address individual s₀.nd.reachable_ms.val) s₀ [] [] := by
  have hidx : ∀ (k : Nat) (hk : k < 6),
      Array.index_usize address (UScalar.ofNatCore k (by scalar_tac)) = ok (address.val.getD k 0#u8) := by
    intro k hk
    have hlt : k < address.val.length := by rw [address.property]; exact hk
    obtain ⟨b, hb, hbv⟩ := LinkStationSend.ok_of_spec
      (Std.Array.index_usize_spec address (UScalar.ofNatCore k (by scalar_tac)) (by simp [address.property]; exact hk))
    rw [hb, hbv]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  unfold fictionet_layer_link.Link.new at hnew
  cases hl : memory.layout config with
  | vis _ _ => simp [hl] at hnew
  | div => simp [hl] at hnew
  | ret l =>
    simp only [hl, bind_tc_ok, Std.bind_ok] at hnew
    cases hf : memory.Arenas.fit Mem arenas l with
    | vis _ _ => simp [hf] at hnew
    | div => simp [hf] at hnew
    | ret b =>
      simp only [hf, bind_tc_ok, Std.bind_ok] at hnew
      cases b with
      | false => simp at hnew
      | true =>
        simp only [↓reduceIte, Std.bind_ok, lift] at hnew
        have h0 := hidx 0 (by omega)
        have h1 := hidx 1 (by omega)
        have h2 := hidx 2 (by omega)
        have h3 := hidx 3 (by omega)
        have h4 := hidx 4 (by omega)
        have h5 := hidx 5 (by omega)
        change Array.index_usize address 0#usize = ok (address.val.getD 0 0#u8) at h0
        change Array.index_usize address 1#usize = ok (address.val.getD 1 0#u8) at h1
        change Array.index_usize address 2#usize = ok (address.val.getD 2 0#u8) at h2
        change Array.index_usize address 3#usize = ok (address.val.getD 3 0#u8) at h3
        change Array.index_usize address 4#usize = ok (address.val.getD 4 0#u8) at h4
        change Array.index_usize address 5#usize = ok (address.val.getD 5 0#u8) at h5
        rw [h0, Std.bind_ok, h1, Std.bind_ok, h2, Std.bind_ok, h3, Std.bind_ok, h4, Std.bind_ok,
          h5, Std.bind_ok] at hnew
        split at hnew
        · simp at hnew
        · rename_i hmac_ok
          have hi1_zero : (address.val.getD 0 0#u8 &&& 1#u8) = 0#u8 := by
            by_contra hne
            apply hmac_ok
            simp only [Bool.true_and, Bool.or_eq_true, bne_iff_ne]
            exact Or.inl hne
          have individual : _root_.Link.Eth.isGroup (macOf address) = false :=
            individual_of_and_one_zero address hi1_zero
          have hrt : nd.REACHABLE_TIME_MS.val = 30000 := by simp [nd.REACHABLE_TIME_MS]
          obtain ⟨rm, st', hsam, hrok⟩ := sample_from_spec (seed ||| 1#u64) nd.REACHABLE_TIME_MS
            (by simp [nd.REACHABLE_TIME_MS, U32.max, U32.rMax, U32.numBits, UScalar.max, UScalar.size, UScalarTy.numBits])
          have hrok' : _root_.Link.Nd.Host.ReachableTimeOk 30000 rm.val := by rwa [hrt] at hrok
          obtain ⟨o1, ho1, -, ho1v⟩ := LinkStationSend.ok_of_spec
            (core.slice.Slice.fill.spec nd.Own.Insts.CoreCloneClone arenas.own.to_slice nd.NO_OWN
              (own_clone_eq _))
          obtain ⟨c1, hc1, -, hc1v⟩ := LinkStationSend.ok_of_spec
            (core.slice.Slice.fill.spec nd.Neighbour6.Insts.CoreCloneClone arenas.neighbours6.to_slice
              nd.NO_NEIGHBOUR6 (nb6_clone_eq _))
          obtain ⟨r1, hr1, -, hr1v⟩ := LinkStationSend.ok_of_spec
            (core.slice.Slice.fill.spec nd.Router6.Insts.CoreCloneClone arenas.routers6.to_slice
              nd.NO_ROUTER6 (router6_clone_eq _))
          obtain ⟨nb1, hnb1, -, hnb1v⟩ := LinkStationSend.ok_of_spec
            (core.slice.Slice.fill.spec Neighbour.Insts.CoreCloneClone arenas.neighbours.to_slice
              NO_NEIGHBOUR (nb_clone_eq _))
          simp only [Slice.length, Array.val_to_slice, arenas.own.property] at ho1v
          simp only [Slice.length, Array.val_to_slice, arenas.neighbours6.property] at hc1v
          simp only [Slice.length, Array.val_to_slice, arenas.routers6.property] at hr1v
          simp only [Slice.length, Array.val_to_slice, arenas.neighbours.property] at hnb1v
          let nd₀ : ArrayNd :=
            { own := arrayMutBack arenas.own o1
              own_len := 0#usize
              cache := arrayMutBack arenas.neighbours6 c1
              routers := arrayMutBack arenas.routers6 r1
              base_reachable_ms := nd.REACHABLE_TIME_MS
              reachable_ms := rm
              retrans_ms := nd.RETRANS_TIMER_MS
              cur_hop_limit := 0#u8
              link_mtu := nd.MAX_ETHERNET_MTU
              dad_transmits := nd.DUP_ADDR_DETECT_TRANSMITS
              loopback := .No
              solicitations := 0#u8
              solicit_at := core.num.U64.MAX
              seed := st'
              generation := 0#u64
              dests := Array.repeat 8#usize nd.NO_DEST6
              enabled := .No
              enabled_at := 0#u64
              rs_delay := 0#u64
              last_rs := .Never
              ns_unheld := .Never
              dest_next := 0#usize }
          have hnd : nd.Nd.new Mem seed arenas.own arenas.neighbours6 arenas.routers6 = ok nd₀ := by
            unfold nd.Nd.new
            simp [lift, hsam, mem_own_mut, mem_cache_mut, mem_routers_mut, array_as_mut_eq, ho1, hc1, hr1, nd₀]
          simp [hnd, mem_nb_mut, array_as_mut_eq, hnb1] at hnew
          subst hnew
          refine ⟨individual, hrok', rfl, fun rm' st'' hsam' => by
            rw [hsam, ok.injEq, Prod.mk.injEq] at hsam'; exact hsam'.1,
            _root_.Link.Calls.State.initial _, .nil rfl, ⟨⟨_, .nil rfl⟩, rfl, rfl, .nil, .nil⟩, ?_⟩
          have hnbv : (arrayMutBack arenas.neighbours nb1).val = List.replicate 8 NO_NEIGHBOUR := by
            rw [arrayMutBack_val _ _ (by rw [hnb1v]; simp)]; simpa using hnb1v
          have hcv : (arrayMutBack arenas.neighbours6 c1).val = List.replicate 8 nd.NO_NEIGHBOUR6 := by
            rw [arrayMutBack_val _ _ (by rw [hc1v]; simp)]; simpa using hc1v
          have hrv : (arrayMutBack arenas.routers6 r1).val = List.replicate 2 nd.NO_ROUTER6 := by
            rw [arrayMutBack_val _ _ (by rw [hr1v]; simp)]; simpa using hr1v
          have hno_nb_kept : NO_NEIGHBOUR.kept = .Empty := by simp [NO_NEIGHBOUR]
          have hno_nb6_addr : nd.NO_NEIGHBOUR6.address = 0#u128 := by simp [nd.NO_NEIGHBOUR6]
          have hno_r6_addr : nd.NO_ROUTER6.address = 0#u128 := by simp [nd.NO_ROUTER6]
          have hno_d6_dest : nd.NO_DEST6.destination = 0#u128 := by simp [nd.NO_DEST6]
          refine
            { medium := rfl
              station_hrd := rfl
              station_hw := rfl
              station_mac := rfl
              station_active := rfl
              station_promisc := rfl
              station_timeout := rfl
              station_broadcasts := by
                intro target mask
                change bytes4 target ∈ ([] : List _root_.Link.Bytes) ↔
                  target ∈ (Std.Array.repeat 5#usize 0#u32).val
                simp only [List.not_mem_nil, false_iff]
                intro member
                have zero : target = 0#u32 := by simpa [Std.Array.repeat] using member
                rw [zero] at mask
                exact (by decide : (0#u32 &&& 3#u32) ≠ 3#u32) mask
              keep_ms_eq := rfl
              transmits_eq := by simp [linkCfg, nd₀, nd.DUP_ADDR_DETECT_TRANSMITS]
              dad_one := by simp [nd₀, nd.DUP_ADDR_DETECT_TRANSMITS]
              loopback_c := rfl
              loopback_s := rfl
              timerSlack_eq := rfl
              bareIp_false := rfl
              maxAddrs4_eq := rfl
              maxAddrs6_eq := rfl
              maxOwedUp_eq := rfl
              maxResolutionOwedUp_eq := rfl
              supportsLifetimes_eq := rfl
              clock_eq := rfl
              addrs4_len := by simp
              addrs4_nodup := by simp
              addrs4_eq := by simp [_root_.Link.Calls.State.initial, linkCfg]
              nb_nodup := by
                intro i j hi _ _ n1 _ hn1 _ hne
                change (arrayMutBack arenas.neighbours nb1).val[i]? = some n1 at hn1
                rw [hnbv] at hn1
                have := List.mem_replicate.mp (List.mem_of_getElem? hn1)
                exact absurd (by rw [this.2, hno_nb_kept]) hne
              nb_resolved_in_table := by
                intro n hn hres
                change n ∈ (arrayMutBack arenas.neighbours nb1).val at hn
                rw [hnbv] at hn
                obtain ⟨-, rfl⟩ := List.mem_replicate.mp hn
                simp [hno_nb_kept] at hres
              table_in_nb := by intro ea hea; simp [_root_.Link.Calls.State.initial] at hea
              table_pro := by intro ea hea; simp [_root_.Link.Calls.State.initial] at hea
              table_nodup := by simp [_root_.Link.Calls.State.initial]
              asked_bound := by intro p hp; simp [_root_.Link.Calls.State.initial] at hp
              asked_spacing := by intro target; simp [_root_.Link.Calls.State.initial, _root_.Link.Arp.RequestSpacing]
              nb_asked_le := by
                intro n hn a ha
                change n ∈ (arrayMutBack arenas.neighbours nb1).val at hn
                rw [hnbv] at hn
                obtain ⟨-, rfl⟩ := List.mem_replicate.mp hn
                simp [NO_NEIGHBOUR] at ha
              unheld_le := ⟨fun u hu => (by cases hu), rfl⟩
              arp_due_bound := by intro h0; simp at h0
              nb_want_unicast := by
                intro n hn hu
                change n ∈ (arrayMutBack arenas.neighbours nb1).val at hn
                rw [hnbv] at hn
                obtain ⟨-, rfl⟩ := List.mem_replicate.mp hn
                simp [hno_nb_kept] at hu
              nb_arp_unresolved_wanted := by
                intro row member unresolved
                change row ∈ (arrayMutBack arenas.neighbours nb1).val at member
                rw [hnbv] at member
                obtain ⟨-, rfl⟩ := List.mem_replicate.mp member
                simp [hno_nb_kept] at unresolved
              nb_arp_attempts := by
                intro row member unresolved
                change row ∈ (arrayMutBack arenas.neighbours nb1).val at member
                rw [hnbv] at member
                obtain ⟨-, rfl⟩ := List.mem_replicate.mp member
                simp [hno_nb_kept] at unresolved
              nb_arp_waiting := by
                intro row member unresolved
                change row ∈ (arrayMutBack arenas.neighbours nb1).val at member
                rw [hnbv] at member
                obtain ⟨-, rfl⟩ := List.mem_replicate.mp member
                simp [hno_nb_kept] at unresolved
              nb_arp_cooldown := by
                intro address expiry active
                change (bytes4 address, expiry) ∈ ([] : List (_root_.Link.Bytes × Nat)) ↔
                  ∃ row ∈ (arrayMutBack arenas.neighbours nb1).val, _
                rw [hnbv]
                simp only [List.not_mem_nil, false_iff]
                rintro ⟨row, member, -, -, time⟩
                obtain ⟨-, rfl⟩ := List.mem_replicate.mp member
                have zero : NO_NEIGHBOUR.until.val = 0 := by unfold NO_NEIGHBOUR; rfl
                omega
              owed_start_lt := by simp
              owed_len_le := by simp
              owed_arp_rel := by simp [ringElems, owedArps, _root_.Link.Calls.State.initial]
              owed_nd_rel := ⟨[], [], .refl _, by simp, by simp [ringElems, owedNds]⟩
              owed_up_start_lt := by simp
              owed_up_len_le := by simp
              owed_up_eq := by simp [ringElems, _root_.Link.Calls.State.initial]
              ipv6_enabled := rfl
              own_len_le := by simp [nd₀]
              own_nonzero := by intro i hi; simp [nd₀] at hi
              own_nodup := by simp [nd₀]
              own_eq := by simp [nd₀, _root_.Link.Calls.State.initial]
              dups_mem := by intro a; simp [nd₀, _root_.Link.Calls.State.initial]
              dups_false := by intro p hp; simp [_root_.Link.Calls.State.initial] at hp
              own_dad_inv := by intro i hi; simp [nd₀] at hi
              own_refused_inv := by intro i hi; simp [nd₀] at hi
              active_count_lt := by
                change activeCount (arrayMutBack arenas.neighbours6 c1).val < 8
                simp [activeCount, hcv, hno_nb6_addr]
              cache_nodup := by
                intro i j hi _ _ n1 _ hn1 _ hne
                change (arrayMutBack arenas.neighbours6 c1).val[i]? = some n1 at hn1
                rw [hcv] at hn1
                have := List.mem_replicate.mp (List.mem_of_getElem? hn1)
                exact absurd (by rw [this.2, hno_nb6_addr]) hne
              cache_nonmcast := by
                intro n hn hnz
                change n ∈ (arrayMutBack arenas.neighbours6 c1).val at hn
                rw [hcv] at hn
                obtain ⟨-, rfl⟩ := List.mem_replicate.mp hn
                exact absurd hno_nb6_addr hnz
              cache_eq := by
                intro a
                change none = ((arrayMutBack arenas.neighbours6 c1).val.find? _).bind _
                simp [hcv, hno_nb6_addr]
              cache_fields := by
                intro n hn hnz
                change n ∈ (arrayMutBack arenas.neighbours6 c1).val at hn
                rw [hcv] at hn
                obtain ⟨-, rfl⟩ := List.mem_replicate.mp hn
                exact absurd hno_nb6_addr hnz
              cache_failed := by
                intro n hn hnz
                change n ∈ (arrayMutBack arenas.neighbours6 c1).val at hn
                rw [hcv] at hn
                obtain ⟨-, rfl⟩ := List.mem_replicate.mp hn
                exact absurd hno_nb6_addr hnz
              nd_cooldown := by
                intro address _ deadline _
                change (none : Option Nat) = some deadline ↔
                  ∃ row ∈ (arrayMutBack arenas.neighbours6 c1).val,
                    row.address = address ∧ row.failed = true ∧ row.deadline.val = deadline
                simp [hcv, nd.NO_NEIGHBOUR6]
              owedNs_perm := by
                change [].Perm ((arrayMutBack arenas.neighbours6 c1).val.filterMap _)
                simp [hcv, hno_nb6_addr]
              nsTimes_bound := by intro a t ht; simp [_root_.Link.Calls.State.initial] at ht
              ns_unheld_le := by intro u hu; cases hu
              cache_spaced_le_since := by
                intro n hn hnz
                change n ∈ (arrayMutBack arenas.neighbours6 c1).val at hn
                rw [hcv] at hn
                obtain ⟨-, rfl⟩ := List.mem_replicate.mp hn
                exact absurd hno_nb6_addr hnz
              retransChangedAt_le := by simp [_root_.Link.Calls.State.initial]
              routers_nodup := by
                intro i j hi _ _ rt1 _ hr1 _ hne
                change (arrayMutBack arenas.routers6 r1).val[i]? = some rt1 at hr1
                rw [hrv] at hr1
                have := List.mem_replicate.mp (List.mem_of_getElem? hr1)
                exact absurd (by rw [this.2, hno_r6_addr]) hne
              routers_eq := by
                intro a
                change none = ((arrayMutBack arenas.routers6 r1).val.find? _).map _
                simp [hrv, hno_r6_addr]
              routers_fields := by
                intro r hr hnz
                change r ∈ (arrayMutBack arenas.routers6 r1).val at hr
                rw [hrv] at hr
                obtain ⟨-, rfl⟩ := List.mem_replicate.mp hr
                exact absurd hno_r6_addr hnz
              dests_nodup := by
                intro i j hi _ _ d1 _ hd1 _ hne
                change (Array.repeat 8#usize nd.NO_DEST6).val[i]? = some d1 at hd1
                rw [Array.repeat_val] at hd1
                have := List.mem_replicate.mp (List.mem_of_getElem? hd1)
                exact absurd (by rw [this.2, hno_d6_dest]) hne
              dests_nonmcast := by
                intro d hd hnz
                change d ∈ (Array.repeat 8#usize nd.NO_DEST6).val at hd
                rw [Array.repeat_val] at hd
                obtain ⟨-, rfl⟩ := List.mem_replicate.mp hd
                exact absurd hno_d6_dest hnz
              dest_next_lt := by simp [nd₀]
              dests_eq := by
                intro a
                change none = ((Array.repeat 8#usize nd.NO_DEST6).val.find? _).map _
                simp [hno_d6_dest]
              vars_eq := by
                simp [_root_.Link.Calls.State.initial, linkCfg, nd₀, nd.MAX_ETHERNET_MTU,
                  nd.REACHABLE_TIME_MS, nd.RETRANS_TIMER_MS]
              mtu_bounds := by simp [nd₀, nd.MAX_ETHERNET_MTU]
              retrans_bounds := by simp [nd₀, nd.RETRANS_TIMER_MS, U32.max, U32.rMax, U32.numBits, UScalar.max, UScalar.size, UScalarTy.numBits]
              reachable_bounds := by
                refine ⟨?_, by simp [nd₀, nd.REACHABLE_TIME_MS, U32.max, U32.rMax, U32.numBits, UScalar.max, UScalar.size, UScalarTy.numBits], by simpa [nd₀, hrt] using hrok'⟩
                unfold _root_.Link.Nd.Host.ReachableTimeOk at hrok'
                simp only [nd₀]; omega
              enabled_eq := by simp [_root_.Link.Calls.State.initial, nd₀]
              enabled_inv := ⟨fun _ => rfl, fun h => by cases h⟩
              rs_len := by simp [_root_.Link.Calls.State.initial, nd₀]
              rs_last := ⟨fun _ => rfl, fun h => absurd rfl h⟩
              rs_solicit_at := fun h => absurd rfl h
              due_bound := by
                refine ⟨le_refl _, fun i hi => by simp [nd₀] at hi, ?_, ?_⟩
                · intro n hn hnz; change n ∈ (arrayMutBack arenas.neighbours6 c1).val at hn
                  rw [hcv] at hn; obtain ⟨-, rfl⟩ := List.mem_replicate.mp hn
                  exact absurd hno_nb6_addr hnz
                · intro r hr hnz; change r ∈ (arrayMutBack arenas.routers6 r1).val at hr
                  rw [hrv] at hr; obtain ⟨-, rfl⟩ := List.mem_replicate.mp hr
                  exact absurd hno_r6_addr hnz }

/-- Extracting the initial state fields from a successful bare-IP `Link.new`. -/
theorem new_ok_bare_ip (config : memory.Config) (arenas : ArrayArenas)
    (address : Std.Array U8 6#usize) (seed : U64) (s₀ : ArrayLink)
    (hnew : fictionet_layer_link.Link.new Mem config arenas .Ip address seed = ok (some s₀)) :
    s₀.medium = .Ip ∧ s₀.addresses_len = 0#usize ∧ s₀.owed_start = 0#usize ∧
    s₀.owed_len = 0#usize ∧ s₀.owed_up_start = 0#usize ∧ s₀.owed_up_len = 0#usize ∧
    s₀.now = 0#u64 ∧ s₀.due = core.num.U64.MAX ∧ s₀.arp_due = core.num.U64.MAX ∧
    s₀.unheld_since = .Never ∧ s₀.keep_ms = KEEP_MS ∧
    s₀.nd.own_len = 0#usize ∧ s₀.nd.link_mtu = 1500#u32 ∧ s₀.nd.cur_hop_limit = 0#u8 ∧
    s₀.nd.retrans_ms = nd.RETRANS_TIMER_MS ∧ s₀.nd.enabled = .No ∧
    s₀.nd.solicit_at = core.num.U64.MAX ∧ s₀.nd.solicitations = 0#u8 ∧
    (∀ n ∈ s₀.neighbours.val, n = NO_NEIGHBOUR) ∧
    (∀ n ∈ s₀.nd.cache.val, n.address = 0#u128) ∧
    (∀ r ∈ s₀.nd.routers.val, r.address = 0#u128) := by
  have hidx : ∀ (k : Nat) (hk : k < 6),
      Array.index_usize address (UScalar.ofNatCore k (by scalar_tac)) = ok (address.val.getD k 0#u8) := by
    intro k hk
    have hlt : k < address.val.length := by rw [address.property]; exact hk
    obtain ⟨b, hb, hbv⟩ := LinkStationSend.ok_of_spec
      (Std.Array.index_usize_spec address (UScalar.ofNatCore k (by scalar_tac)) (by simp [address.property]; exact hk))
    rw [hb, hbv]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  unfold fictionet_layer_link.Link.new at hnew
  cases hl : memory.layout config with
  | vis _ _ => simp [hl] at hnew
  | div => simp [hl] at hnew
  | ret l =>
    simp only [hl, bind_tc_ok, Std.bind_ok] at hnew
    cases hf : memory.Arenas.fit Mem arenas l with
    | vis _ _ => simp [hf] at hnew
    | div => simp [hf] at hnew
    | ret b =>
      simp only [hf, bind_tc_ok, Std.bind_ok] at hnew
      cases b with
      | false => simp at hnew
      | true =>
        simp only [↓reduceIte, Std.bind_ok, lift] at hnew
        have h0 := hidx 0 (by omega); have h1 := hidx 1 (by omega); have h2 := hidx 2 (by omega)
        have h3 := hidx 3 (by omega); have h4 := hidx 4 (by omega); have h5 := hidx 5 (by omega)
        change Array.index_usize address 0#usize = ok (address.val.getD 0 0#u8) at h0
        change Array.index_usize address 1#usize = ok (address.val.getD 1 0#u8) at h1
        change Array.index_usize address 2#usize = ok (address.val.getD 2 0#u8) at h2
        change Array.index_usize address 3#usize = ok (address.val.getD 3 0#u8) at h3
        change Array.index_usize address 4#usize = ok (address.val.getD 4 0#u8) at h4
        change Array.index_usize address 5#usize = ok (address.val.getD 5 0#u8) at h5
        rw [h0, Std.bind_ok, h1, Std.bind_ok, h2, Std.bind_ok, h3, Std.bind_ok, h4, Std.bind_ok,
          h5, Std.bind_ok] at hnew
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hnew
        obtain ⟨rm, st', hsam, -⟩ := sample_from_spec (seed ||| 1#u64) nd.REACHABLE_TIME_MS
          (by simp [nd.REACHABLE_TIME_MS, U32.max, U32.rMax, U32.numBits, UScalar.max, UScalar.size, UScalarTy.numBits])
        obtain ⟨o1, ho1, -, -⟩ := LinkStationSend.ok_of_spec
          (core.slice.Slice.fill.spec nd.Own.Insts.CoreCloneClone arenas.own.to_slice nd.NO_OWN (own_clone_eq _))
        obtain ⟨c1, hc1, -, hc1v⟩ := LinkStationSend.ok_of_spec
          (core.slice.Slice.fill.spec nd.Neighbour6.Insts.CoreCloneClone arenas.neighbours6.to_slice nd.NO_NEIGHBOUR6 (nb6_clone_eq _))
        obtain ⟨r1, hr1, -, hr1v⟩ := LinkStationSend.ok_of_spec
          (core.slice.Slice.fill.spec nd.Router6.Insts.CoreCloneClone arenas.routers6.to_slice nd.NO_ROUTER6 (router6_clone_eq _))
        obtain ⟨nb1, hnb1, -, hnb1v⟩ := LinkStationSend.ok_of_spec
          (core.slice.Slice.fill.spec Neighbour.Insts.CoreCloneClone arenas.neighbours.to_slice NO_NEIGHBOUR (nb_clone_eq _))
        simp only [Slice.length, Array.val_to_slice, arenas.neighbours6.property] at hc1v
        simp only [Slice.length, Array.val_to_slice, arenas.routers6.property] at hr1v
        simp only [Slice.length, Array.val_to_slice, arenas.neighbours.property] at hnb1v
        let nd₀ : ArrayNd :=
          { own := arrayMutBack arenas.own o1, own_len := 0#usize,
            cache := arrayMutBack arenas.neighbours6 c1, routers := arrayMutBack arenas.routers6 r1,
            base_reachable_ms := nd.REACHABLE_TIME_MS, reachable_ms := rm, retrans_ms := nd.RETRANS_TIMER_MS,
            cur_hop_limit := 0#u8, link_mtu := nd.MAX_ETHERNET_MTU, dad_transmits := nd.DUP_ADDR_DETECT_TRANSMITS,
            loopback := .No, solicitations := 0#u8, solicit_at := core.num.U64.MAX, seed := st',
            generation := 0#u64, dests := Array.repeat 8#usize nd.NO_DEST6, enabled := .No, enabled_at := 0#u64,
            rs_delay := 0#u64, last_rs := .Never, ns_unheld := .Never, dest_next := 0#usize }
        have hnd : nd.Nd.new Mem seed arenas.own arenas.neighbours6 arenas.routers6 = ok nd₀ := by
          unfold nd.Nd.new
          simp [lift, hsam, mem_own_mut, mem_cache_mut, mem_routers_mut, array_as_mut_eq, ho1, hc1, hr1, nd₀]
        simp [hnd, mem_nb_mut, array_as_mut_eq, hnb1] at hnew
        subst hnew
        have hnbv : (arrayMutBack arenas.neighbours nb1).val = List.replicate 8 NO_NEIGHBOUR := by
          rw [arrayMutBack_val _ _ (by rw [hnb1v]; simp)]; simpa using hnb1v
        have hcv : (arrayMutBack arenas.neighbours6 c1).val = List.replicate 8 nd.NO_NEIGHBOUR6 := by
          rw [arrayMutBack_val _ _ (by rw [hc1v]; simp)]; simpa using hc1v
        have hrv : (arrayMutBack arenas.routers6 r1).val = List.replicate 2 nd.NO_ROUTER6 := by
          rw [arrayMutBack_val _ _ (by rw [hr1v]; simp)]; simpa using hr1v
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [nd₀, nd.MAX_ETHERNET_MTU], rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
        · intro n hn; change n ∈ (arrayMutBack arenas.neighbours nb1).val at hn
          rw [hnbv] at hn; exact (List.mem_replicate.mp hn).2
        · intro n hn; change n ∈ (arrayMutBack arenas.neighbours6 c1).val at hn
          rw [hcv] at hn; obtain ⟨-, rfl⟩ := List.mem_replicate.mp hn; simp [nd.NO_NEIGHBOUR6]
        · intro r hr; change r ∈ (arrayMutBack arenas.routers6 r1).val at hr
          rw [hrv] at hr; obtain ⟨-, rfl⟩ := List.mem_replicate.mp hr; simp [nd.NO_ROUTER6]

/-- A newly constructed Link has the entire upward ring available for notices. -/
theorem new_resolution_capacity (config : memory.Config) (arenas : ArrayArenas)
    (medium : Medium) (address : Std.Array U8 6#usize) (seed : U64) (s : ArrayLink)
    (run : fictionet_layer_link.Link.new Mem config arenas medium address seed = ok (some s)) :
    ResolutionCapacity s := by
  cases medium with
  | Ip =>
    have empty := (new_ok_bare_ip config arenas address seed s run).2.2.2.2.2.1
    exact resolution_capacity_of_ordinary_length s (by rw [empty]; decide)
  | Ethernet =>
    obtain ⟨individual, _, _, _, q, steps, _, inv⟩ := new_ok_refines_eth config arenas address seed s run
    have initial : q = _root_.Link.Calls.State.initial (linkCfg address individual s.nd.reachable_ms.val) := by
      generalize trace : ([] : List _root_.Link.Calls.Ev) = events at steps
      cases steps with
      | nil start => exact start
      | snoc _ _ => simp at trace
    have empty : q.nd.owedUp = [] := by rw [initial]; rfl
    have len := congrArg List.length inv.owed_up_eq
    rw [empty] at len
    have zero : s.owed_up_len.val = 0 := by simpa [ringElems] using len.symm
    exact resolution_capacity_of_ordinary_length s (by omega)

#print axioms new_resolution_capacity

/-! ## Clock advancement (`tick`) and ARP table expiry flushing -/

/-- Advancing `s.now` to `now'` (`s.now ≤ now'`) preserves `StateInv` via `State.at`. -/
theorem StateInv.tick {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (now' : U64) (hle : s.now.val ≤ now'.val) :
    StateInv c { s with now := now' } (q.at now'.val) := by
  refine
    { medium := inv.medium
      station_hrd := inv.station_hrd
      station_hw := inv.station_hw
      station_mac := inv.station_mac
      station_active := inv.station_active
      station_promisc := inv.station_promisc
      station_timeout := inv.station_timeout
      station_broadcasts := inv.station_broadcasts
      keep_ms_eq := inv.keep_ms_eq
      transmits_eq := inv.transmits_eq
      dad_one := inv.dad_one
      loopback_c := inv.loopback_c
      loopback_s := inv.loopback_s
      timerSlack_eq := inv.timerSlack_eq
      bareIp_false := inv.bareIp_false
      maxAddrs4_eq := inv.maxAddrs4_eq
      maxAddrs6_eq := inv.maxAddrs6_eq
      maxOwedUp_eq := inv.maxOwedUp_eq
      maxResolutionOwedUp_eq := inv.maxResolutionOwedUp_eq
      supportsLifetimes_eq := inv.supportsLifetimes_eq
      clock_eq := rfl
      addrs4_len := inv.addrs4_len
      addrs4_nodup := inv.addrs4_nodup
      addrs4_eq := inv.addrs4_eq
      nb_nodup := inv.nb_nodup
      nb_resolved_in_table := fun n hn hr hlt =>
        inv.nb_resolved_in_table n hn hr (Nat.lt_of_le_of_lt hle hlt)
      table_in_nb := fun ea hea hlt =>
        inv.table_in_nb ea hea (Nat.lt_of_le_of_lt hle hlt)
      table_pro := fun ea hea =>
        let ⟨h1, h2, h3, h4⟩ := inv.table_pro ea hea
        ⟨h1, h2, h3, Nat.le_trans h4 hle⟩
      table_nodup := inv.table_nodup
      asked_bound := fun p hp => by
        rcases inv.asked_bound p hp with h | h
        · exact Or.inl h
        · exact Or.inr (Nat.le_trans h hle)
      nb_arp_unresolved_wanted := inv.nb_arp_unresolved_wanted
      nb_arp_attempts := inv.nb_arp_attempts
      nb_arp_waiting := fun row member unresolved => by
        obtain ⟨cooldown, table⟩ := inv.nb_arp_waiting row member unresolved
        exact ⟨fun expiry prior => (cooldown expiry prior).trans hle,
          fun counted entry found same => (table counted entry found same).trans hle⟩
      nb_arp_cooldown := fun address expiry active => inv.nb_arp_cooldown address expiry (Nat.lt_of_le_of_lt hle active)
      asked_spacing := inv.asked_spacing
      nb_asked_le := fun n hn a ha => Nat.le_trans (inv.nb_asked_le n hn a ha) hle
      unheld_le := ⟨fun u hu => Nat.le_trans (inv.unheld_le.1 u hu) hle, inv.unheld_le.2⟩
      arp_due_bound := inv.arp_due_bound
      nb_want_unicast := inv.nb_want_unicast
      owed_start_lt := inv.owed_start_lt
      owed_len_le := inv.owed_len_le
      owed_arp_rel := inv.owed_arp_rel
      owed_nd_rel := by
        obtain ⟨dropped, live, heq, hdrop, hlive⟩ := inv.owed_nd_rel
        refine ⟨dropped, live, heq, fun x hx => ?_, hlive.imp fun {out sol} h => ?_⟩
        · rcases hdrop x hx with hmd | ⟨h1, h2, h3⟩
          · exact Or.inl hmd
          · exact Or.inr ⟨h1, h2, Nat.lt_of_lt_of_le h3 hle⟩
        · refine ⟨Nat.le_trans h.1 ?_, h.2⟩
          change q.arp.clock ≤ now'.val
          rw [inv.clock_eq]; exact hle
      owed_up_start_lt := inv.owed_up_start_lt
      owed_up_len_le := inv.owed_up_len_le
      owed_up_eq := inv.owed_up_eq
      ipv6_enabled := inv.ipv6_enabled
      own_len_le := inv.own_len_le
      own_nonzero := inv.own_nonzero
      own_nodup := inv.own_nodup
      own_eq := inv.own_eq
      dups_mem := inv.dups_mem
      dups_false := inv.dups_false
      own_dad_inv := fun i hi o ho ht => by
        obtain ⟨h1, h1r, h2, h3, h4⟩ := inv.own_dad_inv i hi o ho ht
        exact ⟨h1, h1r, Nat.le_trans h2 hle, h3, fun h =>
          let ⟨a, b, c⟩ := h4 h; ⟨a, Nat.le_trans b hle, c⟩⟩
      own_refused_inv := fun i hi o ho ht => by
        obtain ⟨h1, h2⟩ := inv.own_refused_inv i hi o ho ht
        exact ⟨h1, fun t ht => let ⟨a, b, c⟩ := h2 t ht; ⟨a, b, Nat.le_trans c hle⟩⟩
      active_count_lt := inv.active_count_lt
      cache_nodup := inv.cache_nodup
      cache_nonmcast := inv.cache_nonmcast
      cache_eq := inv.cache_eq
      cache_fields := fun n hn hnz => by
        obtain ⟨h1, h2, h3, h4, h5, h5a, h5b, h5c, h6, h7⟩ := inv.cache_fields n hn hnz
        exact ⟨h1, Nat.le_trans h2 hle, h3, h4, h5, h5a, h5b, h5c, h6, fun t ht => Nat.le_trans (h7 t ht) hle⟩
      cache_failed := inv.cache_failed
      nd_cooldown := inv.nd_cooldown.later hle
      owedNs_perm := inv.owedNs_perm
      nsTimes_bound := inv.nsTimes_bound
      ns_unheld_le := fun u hu => Nat.le_trans (inv.ns_unheld_le u hu) hle
      cache_spaced_le_since := inv.cache_spaced_le_since
      retransChangedAt_le := Nat.le_trans inv.retransChangedAt_le hle
      routers_nodup := inv.routers_nodup
      routers_eq := inv.routers_eq
      routers_fields := fun r hr hnz =>
        let ⟨h1, h2⟩ := inv.routers_fields r hr hnz
        ⟨Nat.le_trans h1 hle, h2⟩
      dests_nodup := inv.dests_nodup
      dests_nonmcast := inv.dests_nonmcast
      dest_next_lt := inv.dest_next_lt
      dests_eq := inv.dests_eq
      vars_eq := inv.vars_eq
      mtu_bounds := inv.mtu_bounds
      retrans_bounds := inv.retrans_bounds
      reachable_bounds := inv.reachable_bounds
      enabled_eq := inv.enabled_eq
      enabled_inv := ⟨inv.enabled_inv.1, fun he =>
        let ⟨h1, h2, h3⟩ := inv.enabled_inv.2 he
        ⟨Nat.le_trans h1 hle, h2, h3⟩⟩
      rs_len := ⟨inv.rs_len.1, inv.rs_len.2.1, fun a ha => Nat.le_trans (inv.rs_len.2.2 a ha) hle⟩
      rs_last := ⟨inv.rs_last.1, fun h =>
        let ⟨l, h1, h2, h3⟩ := inv.rs_last.2 h
        ⟨l, h1, Nat.le_trans h2 hle, h3⟩⟩
      rs_solicit_at := inv.rs_solicit_at
      due_bound := inv.due_bound }

/-- Updating `q.nd.missedDeadline` monotonically preserves `StateInv`. -/
theorem StateInv.with_missedDeadline {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (m : Bool)
    (hmono : q.nd.missedDeadline = true → m = true) :
    StateInv c s { q with nd := { q.nd with missedDeadline := m } } :=
  { inv with
    owed_nd_rel := by
      obtain ⟨dropped, live, heq, hdrop, hlive⟩ := inv.owed_nd_rel
      refine ⟨dropped, live, heq, fun x hx => ?_,
        hlive.imp fun _ _ h => by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned] using h⟩
      rcases hdrop x hx with hmd | hrest
      · exact Or.inl (hmono hmd)
      · exact Or.inr hrest }

/-- Erasing one expired ARP table entry preserves `StateInv`. -/
theorem StateInv.flush_one {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (e : _root_.Link.Arp.Entry) (a : Nat)
    (hmem : (e, a) ∈ q.arp.table) (hexp : a + c.station.timeout ≤ q.arp.clock) :
    ∃ m,
      _root_.Link.Calls.Step c q (.station (.flush q.arp.clock e a))
        { q with arp := { q.arp with table := q.arp.table.erase (e, a) },
                 nd := { q.nd with missedDeadline := m } } ∧
      StateInv c s
        { q with arp := { q.arp with table := q.arp.table.erase (e, a) },
                 nd := { q.nd with missedDeadline := m } } := by
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd q.arp.clock
  have hstep : _root_.Link.Calls.Step c q (.station (.flush q.arp.clock e a))
      { q with arp := { q.arp with table := q.arp.table.erase (e, a) },
               nd := { q.nd with missedDeadline := m } } := by
    refine ⟨{ q.arp with table := q.arp.table.erase (e, a) }, m, ?_, hm, rfl, ?_⟩
    · exact ⟨le_refl _, hmem, hexp, rfl⟩
    · exact ⟨(fun _ _ _ h => by cases h), Or.inr inv.bareIp_false⟩
  refine ⟨m, hstep, ?_⟩
  have hne_ea : ∀ ea : _root_.Link.Arp.Entry × Nat,
      q.arp.clock < ea.2 + c.station.timeout → ea ≠ (e, a) := by
    intro ea hlt heq; subst heq; omega
  have hmem_erase : ∀ ea : _root_.Link.Arp.Entry × Nat,
      q.arp.clock < ea.2 + c.station.timeout →
      (ea ∈ q.arp.table.erase (e, a) ↔ ea ∈ q.arp.table) := by
    intro ea hlt
    exact List.mem_erase_of_ne (hne_ea ea hlt)
  refine (StateInv.with_missedDeadline (q := { q with arp := { q.arp with table := q.arp.table.erase (e, a) } }) ?_ m (fun h => hm.mpr (Or.inl h)))
  exact
    { inv with
      nb_resolved_in_table := fun n hn hr hlt => by
        obtain ⟨a', hmem', ha'⟩ := inv.nb_resolved_in_table n hn hr hlt
        refine ⟨a', (hmem_erase _ ?_).mpr hmem', ha'⟩
        have hkeq : c.station.timeout = s.keep_ms.val := inv.station_timeout
        have hclk : q.arp.clock = s.now.val := inv.clock_eq
        omega
      table_in_nb := fun ea hea hlt =>
        inv.table_in_nb ea (List.mem_of_mem_erase hea) hlt
      nb_arp_waiting := fun row member unresolved => by
        obtain ⟨cooldown, table⟩ := inv.nb_arp_waiting row member unresolved
        exact ⟨cooldown, fun counted entry found same =>
          table counted entry (List.mem_of_mem_erase found) same⟩
      table_pro := fun ea hea => inv.table_pro ea (List.mem_of_mem_erase hea)
      table_nodup := by
        have hsub : (q.arp.table.erase (e, a)).Sublist q.arp.table := List.erase_sublist
        exact (hsub.map (·.1.spa)).nodup inv.table_nodup }

/-- Concatenating two runs. -/
theorem runs_append {S E : Type} {init : S → Prop} {step : S → E → S → Prop}
    {l₁ l₂ : List E} {q₁ q₂ : S}
    (h₁ : Machines.Rfc.Runs init step l₁ q₁)
    (h₂ : Machines.Rfc.Runs (fun x => x = q₁) step l₂ q₂) :
    Machines.Rfc.Runs init step (l₁ ++ l₂) q₂ := by
  induction h₂ with
  | nil h => subst h; simpa using h₁
  | snoc _ hstep ih =>
    rw [← List.append_assoc]
    exact .snoc ih hstep

/-- Flush all expired ARP table entries via a silent sequence of `.station (.flush ...)` events. -/
private theorem StateInv.flush_expired_nd_aux (n : Nat) {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (hlen : q.arp.table.length ≤ n) :
    ∃ es q', Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es,
        (_root_.Link.Calls.rfc c).below e = [] ∧ (_root_.Link.Calls.rfc c).above e = [] ∧
        (_root_.Link.Calls.rfc c).up e = [] ∧ (_root_.Link.Calls.rfc c).down e = [] ∧
        (_root_.Link.Calls.rfc c).time e = some q.arp.clock) ∧
      q'.arp.clock = q.arp.clock ∧
      StateInv c s q' ∧
      (∀ ea ∈ q'.arp.table, q'.arp.clock < ea.2 + c.station.timeout) ∧
      (q.nd.missedDeadline = false → ¬ q.nd.Overdue c q.arp.clock → q'.nd = q.nd) := by
  induction n generalizing q with
  | zero =>
    have hemp : q.arp.table = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    exact ⟨[], q, .nil rfl, by simp, rfl, inv, by simp [hemp], fun _ _ => rfl⟩
  | succ k ih =>
    by_cases hall : ∀ ea ∈ q.arp.table, q.arp.clock < ea.2 + c.station.timeout
    · exact ⟨[], q, .nil rfl, by simp, rfl, inv, hall, fun _ _ => rfl⟩
    · have hex : ∃ ea ∈ q.arp.table, ea.2 + c.station.timeout ≤ q.arp.clock := by
        by_contra hno
        apply hall
        intro ea hea
        by_contra hle
        exact hno ⟨ea, hea, by omega⟩
      obtain ⟨⟨e, a⟩, hmem, hexp⟩ := hex
      obtain ⟨m, hstep, inv1⟩ := inv.flush_one e a hmem hexp
      have hlen1 : (q.arp.table.erase (e, a)).length ≤ k := by
        have hlt := List.length_erase_of_mem hmem
        omega
      obtain ⟨es, q', hruns, hsil, hclk, inv', hfresh, quiet⟩ := ih inv1 hlen1
      refine ⟨.station (.flush q.arp.clock e a) :: es, q', ?_, ?_, hclk, inv', hfresh, ?_⟩
      · have h0 : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) [] q :=
          .nil rfl
        have h1 : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c)
            [.station (.flush q.arp.clock e a)]
            { q with arp := { q.arp with table := q.arp.table.erase (e, a) },
                     nd := { q.nd with missedDeadline := m } } :=
          .snoc h0 hstep
        simpa using runs_append h1 hruns
      · intro ev hev
        rcases List.mem_cons.mp hev with rfl | hrest
        · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · exact hsil ev hrest
      · intro missed overdue
        obtain ⟨_, reported, -, recorded, assembled, -⟩ := hstep
        have same : reported = m := (congrArg (fun state => state.nd.missedDeadline) assembled).symm
        have clear : m = false := by
          cases value : m with
          | false => rfl
          | true =>
            exfalso
            rw [← same] at value
            rcases recorded.mp value with prior | late
            · rw [missed] at prior
              cases prior
            · exact overdue late
        have unchanged : { q.nd with missedDeadline := m } = q.nd := by
          rw [clear, ← missed]
        have quiet' := quiet (by rw [unchanged]; exact missed) (by rw [unchanged]; exact overdue)
        rw [unchanged] at quiet'
        exact quiet'

/-- Clearing expired ARP entries preserves neighbor discovery when its deadlines are current. -/
theorem StateInv.flush_expired_with_nd {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) :
    ∃ es q', Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es,
        (_root_.Link.Calls.rfc c).below e = [] ∧ (_root_.Link.Calls.rfc c).above e = [] ∧
        (_root_.Link.Calls.rfc c).up e = [] ∧ (_root_.Link.Calls.rfc c).down e = [] ∧
        (_root_.Link.Calls.rfc c).time e = some q.arp.clock) ∧
      q'.arp.clock = q.arp.clock ∧
      StateInv c s q' ∧
      (∀ ea ∈ q'.arp.table, q'.arp.clock < ea.2 + c.station.timeout) ∧
      (q.nd.missedDeadline = false → ¬ q.nd.Overdue c q.arp.clock → q'.nd = q.nd) :=
  inv.flush_expired_nd_aux q.arp.table.length (le_refl _)


theorem StateInv.flush_expired {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) :
    ∃ es q', Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es,
        (_root_.Link.Calls.rfc c).below e = [] ∧ (_root_.Link.Calls.rfc c).above e = [] ∧
        (_root_.Link.Calls.rfc c).up e = [] ∧ (_root_.Link.Calls.rfc c).down e = [] ∧
        (_root_.Link.Calls.rfc c).time e = some q.arp.clock) ∧
      q'.arp.clock = q.arp.clock ∧
      StateInv c s q' ∧
      (∀ ea ∈ q'.arp.table, q'.arp.clock < ea.2 + c.station.timeout) :=
  by
    obtain ⟨es, final, steps, sides, clock, valid, fresh, _⟩ := inv.flush_expired_with_nd
    exact ⟨es, final, steps, sides, clock, valid, fresh⟩

/-- With every entry within its timeout and the hold-back over, the pair of
an address `x` the cache does not hold is dropped (`Station.Ev.forget`, the
bounded-memory relaxation), so RFC 826's table holds no pair for `x`. -/
theorem StateInv.forget_unkept {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (x : U32)
    (hover : ∀ u : U64, s.unheld_since = .At u → u.val + s.keep_ms.val ≤ s.now.val)
    (hnot : ∀ n ∈ s.neighbours.val, n.kept = .Resolved → s.now.val < n.until.val → n.address ≠ x)
    (hfresh : ∀ ea ∈ q.arp.table, q.arp.clock < ea.2 + c.station.timeout) :
    ∃ es q', Machines.Rfc.Runs (fun y => y = q) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es,
        (_root_.Link.Calls.rfc c).below e = [] ∧ (_root_.Link.Calls.rfc c).above e = [] ∧
        (_root_.Link.Calls.rfc c).up e = [] ∧ (_root_.Link.Calls.rfc c).down e = [] ∧
        (_root_.Link.Calls.rfc c).time e = none) ∧
      q'.arp.clock = q.arp.clock ∧ q'.addrs4 = q.addrs4 ∧ q'.nd = q.nd ∧
      StateInv c s q' ∧
      (∀ ea ∈ q'.arp.table, q'.arp.clock < ea.2 + c.station.timeout) ∧
      (∀ ea ∈ q'.arp.table, ea.1.spa ≠ bytes4 x) := by
  by_cases hex : ∃ ea ∈ q.arp.table, ea.1.spa = bytes4 x
  swap
  · exact ⟨[], q, .nil rfl, by simp, rfl, rfl, rfl, inv, hfresh, fun ea hea h => hex ⟨ea, hea, h⟩⟩
  obtain ⟨⟨e, a⟩, hmem, hspa⟩ := hex
  have hkeq : c.station.timeout = s.keep_ms.val := inv.station_timeout
  have hclk : q.arp.clock = s.now.val := inv.clock_eq
  have hlive : s.now.val < a + s.keep_ms.val := by
    have := hfresh _ hmem; rw [hclk, hkeq] at this; exact this
  have hover' : _root_.Link.Station.HoldBackOver c.station.timeout q.arp.heldBack q.arp.clock := by
    rcases inv.table_in_nb _ hmem hlive with ⟨n, hn, hnr, hne, -, hnu⟩ | ⟨u, hu⟩
    · exfalso
      apply hnot n hn hnr (by rw [hnu]; exact hlive)
      apply bytes4_inj
      rw [← hspa]
      simp only at hne
      rw [hne]
    · refine ⟨u.val, ?_, ?_⟩
      · rw [inv.unheld_le.2, hu]; rfl
      · rw [hkeq, hclk]; exact hover u hu
  let q' : _root_.Link.Calls.State :=
    { q with arp := { q.arp with table := q.arp.table.erase (e, a) } }
  have hstep : _root_.Link.Calls.Step c q (.station (.forget e a)) q' :=
    ⟨{ q.arp with table := q.arp.table.erase (e, a) }, q.nd.missedDeadline, ⟨hmem, hover', rfl⟩,
      rfl, rfl, (fun _ _ _ h => by cases h), Or.inr inv.bareIp_false⟩
  have hnodup : q.arp.table.Nodup := List.Nodup.of_map _ inv.table_nodup
  have hmem_erase : ∀ ea, ea.1.spa ≠ bytes4 x →
      (ea ∈ q.arp.table.erase (e, a) ↔ ea ∈ q.arp.table) := by
    intro ea hne
    refine List.mem_erase_of_ne (fun h => hne ?_)
    rw [h]; exact hspa
  have hinv' : StateInv c s q' :=
    { inv with
      nb_resolved_in_table := fun n hn hr hlt => by
        obtain ⟨a', hmem', ha'⟩ := inv.nb_resolved_in_table n hn hr hlt
        refine ⟨a', (hmem_erase _ ?_).mpr hmem', ha'⟩
        intro h
        exact hnot n hn hr hlt (bytes4_inj h)
      table_in_nb := fun ea hea hlt =>
        inv.table_in_nb ea (List.mem_of_mem_erase hea) hlt
      nb_arp_waiting := fun row member unresolved => by
        obtain ⟨cooldown, table⟩ := inv.nb_arp_waiting row member unresolved
        exact ⟨cooldown, fun counted entry found same =>
          table counted entry (List.mem_of_mem_erase found) same⟩
      table_pro := fun ea hea => inv.table_pro ea (List.mem_of_mem_erase hea)
      table_nodup := by
        have hsub : (q.arp.table.erase (e, a)).Sublist q.arp.table := List.erase_sublist
        exact (hsub.map (·.1.spa)).nodup inv.table_nodup }
  refine ⟨[.station (.forget e a)], q', .snoc (log := []) (.nil rfl) hstep, ?_, rfl, rfl, rfl, hinv',
    fun ea hea => hfresh ea (List.mem_of_mem_erase hea), ?_⟩
  · intro ev hev
    simp only [List.mem_singleton] at hev
    subst hev
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · intro ea hea heq
    obtain ⟨hne, hin⟩ := (List.Nodup.mem_erase_iff hnodup).mp hea
    exact hne (List.inj_on_of_nodup_map inv.table_nodup hin hmem (by rw [heq, hspa]))

/-- Invert a successful Result bind. -/
theorem bind_success {α β : Type} {r : Result α} {f : α → Result β} {y : β}
    (h : (r >>= f) = ok y) : ∃ x, r = ok x ∧ f x = ok y := by
  cases r with
  | ret x => exact ⟨x, rfl, by simpa only [bind_tc_ok] using h⟩
  | vis e k => simp only [bind_tc_vis, vis_not_ok] at h
  | div => simp only [bind_tc_div, div_not_ok] at h

private theorem emit_dad_owed_up_eq (s next : ArrayLink) (now : U64) (idx : Usize)
    (out written : Slice U8) (run : discovery.Link.emit_dad Mem s now idx out = ok (next, written)) :
    next.owed_up_len = s.owed_up_len := by
  unfold discovery.Link.emit_dad at run
  repeat' obtain ⟨_, _, run⟩ := bind_success run
  exact (congrArg (fun result => result.1.owed_up_len) (Result.ok_injective run)).symm

private theorem emit_ns_owed_up_eq (s next : ArrayLink) (now : U64) (idx : Usize)
    (out written : Slice U8) (run : discovery.Link.emit_ns Mem s now idx out = ok (next, written)) :
    next.owed_up_len = s.owed_up_len := by
  unfold discovery.Link.emit_ns at run
  repeat' obtain ⟨_, _, run⟩ := bind_success run
  exact (congrArg (fun result => result.1.owed_up_len) (Result.ok_injective run)).symm

private theorem emit_rs_owed_up_eq (s next : ArrayLink) (now : U64)
    (out written : Slice U8) (run : discovery.Link.emit_rs Mem s now out = ok (next, written)) :
    next.owed_up_len = s.owed_up_len := by
  unfold discovery.Link.emit_rs at run
  repeat' obtain ⟨_, _, run⟩ := bind_success run
  exact (congrArg (fun result => result.1.owed_up_len) (Result.ok_injective run)).symm

private theorem write_nd_ready_owed_up_eq (s next : ArrayLink) (now : U64)
    (out written : Slice U8) (ready : Bool)
    (run : discovery.Link.write_nd_ready Mem s now out = ok (ready, next, written)) :
    next.owed_up_len = s.owed_up_len := by
  unfold discovery.Link.write_nd_ready at run
  obtain ⟨idx, _, run⟩ := bind_success run
  split at run
  · obtain ⟨⟨after, wire⟩, emitted, finished⟩ := bind_success run
    have same : after = next := congrArg (fun result => result.2.1) (Result.ok_injective finished)
    rw [← same]
    exact emit_dad_owed_up_eq s after now idx out wire emitted
  · obtain ⟨idx, _, run⟩ := bind_success run
    obtain ⟨_, _, run⟩ := bind_success run
    split at run
    · obtain ⟨⟨after, wire⟩, emitted, finished⟩ := bind_success run
      have same : after = next := congrArg (fun result => result.2.1) (Result.ok_injective finished)
      rw [← same]
      exact emit_ns_owed_up_eq s after now idx out wire emitted
    · obtain ⟨_, _, run⟩ := bind_success run
      split at run
      · obtain ⟨⟨after, wire⟩, emitted, finished⟩ := bind_success run
        have same : after = next := congrArg (fun result => result.2.1) (Result.ok_injective finished)
        rw [← same]
        exact emit_rs_owed_up_eq s after now out wire emitted
      · exact (congrArg (fun result => result.2.1.owed_up_len) (Result.ok_injective run)).symm

private theorem write_request_owed_up_eq (s next : ArrayLink) (out written : Slice U8)
    (run : Link.write_request Mem s out = ok (next, written)) :
    next.owed_up_len = s.owed_up_len := by
  unfold Link.write_request at run
  repeat' obtain ⟨_, _, run⟩ := bind_success run
  split at run
  · exact (congrArg (fun result => result.1.owed_up_len) (Result.ok_injective run)).symm
  · repeat' obtain ⟨_, _, run⟩ := bind_success run
    exact (congrArg (fun result => result.1.owed_up_len) (Result.ok_injective run)).symm

private theorem pop_owed_up_eq (s next : ArrayLink) (offset : Usize) (item : Owed)
    (run : Link.pop_owed Mem s offset = ok (item, next)) :
    next.owed_up_len = s.owed_up_len := by
  unfold Link.pop_owed at run
  repeat' obtain ⟨_, _, run⟩ := bind_success run
  exact (congrArg (fun result => result.2.owed_up_len) (Result.ok_injective run)).symm

/-- A Link control emission itself neither enqueues nor removes upward records. -/
theorem emit_owed_up_eq (s next : ArrayLink) (now : U64) (out written : Slice U8)
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
      Mem s now out = ok (next, written)) :
    next.owed_up_len = s.owed_up_len := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at run
  rw [advance_spec, Std.bind_ok] at run
  generalize clocked : (if callNow now > s.now then callNow now else s.now) = clock at run
  obtain ⟨_, _, run⟩ := bind_success run
  split at run
  · obtain ⟨⟨ready, after, wire⟩, emitted, run⟩ := bind_success run
    simp only [uncurry_apply_pair] at run
    have sameUp := write_nd_ready_owed_up_eq _ after _ out wire ready emitted
    split at run
    · obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective run)
      exact sameUp
    · exact (write_request_owed_up_eq _ _ _ _ run).trans sameUp
  · obtain ⟨⟨item, after⟩, popped, run⟩ := bind_success run
    simp only [uncurry_apply_pair] at run
    have sameUp := pop_owed_up_eq _ after _ item popped
    cases item <;>
      (repeat' obtain ⟨_, _, run⟩ := bind_success run)
    all_goals
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective run)
      exact sameUp

#print axioms emit_owed_up_eq

end LinkLayerState

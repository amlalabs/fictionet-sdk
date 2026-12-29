import LinkLayer.Lemmas.Nd.HostRfc
import LinkLayer.Lemmas.StationSend
import LinkRfc

/-! # Octets of the addresses the link reads

`macOf`, `bytes4`, `bytes16` and `ip6Of` give the rules' octets of a native address, and no two addresses have the same. -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerState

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

end LinkLayerState

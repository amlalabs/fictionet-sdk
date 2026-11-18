import Http2EngineLocal

/-! # PINGs of ours

The pieces `ping` (RFC 9113 section 6.7) needs: the opaque data read as a
64-bit key the way the spec reads it (`pingKey`, big-endian).
-/

open Aeneas Aeneas.Std Result
open Http2EngineView
open Http2Spec Http2Spec.Interface

namespace Http2EnginePing

/-- Little-endian octets as a number. -/
def leNat : List Byte → Nat
  | [] => 0
  | b :: l => b.toNat + 256 * leNat l

theorem leNat_lt : ∀ l : List Byte, leNat l < 2 ^ (8 * l.length)
  | [] => by simp [leNat]
  | b :: l => by
    have ih := leNat_lt l
    have hb := b.isLt
    simp only [leNat, List.length_cons]
    rw [show 8 * (l.length + 1) = 8 + 8 * l.length by ring, Nat.pow_add]
    omega

/-- `BitVec.fromLEBytes` is the little-endian value of its octets. -/
theorem fromLEBytes_toNat : ∀ l : List Byte, (BitVec.fromLEBytes l).toNat = leNat l
  | [] => by simp [BitVec.fromLEBytes, leNat]
  | b :: l => by
    have ih := fromLEBytes_toNat l
    have hl := leNat_lt l
    have hb := b.isLt
    unfold BitVec.fromLEBytes
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth, ih]
    have hp : 0 < 2 ^ (8 * l.length) := Nat.two_pow_pos _
    have hN : 2 ^ (8 * (b :: l).length) = 2 ^ (8 * l.length) * 256 := by
      simp only [List.length_cons]; rw [show 8 * (l.length + 1) = 8 * l.length + 8 by ring, Nat.pow_add]
    have hbt : b.toNat < 256 := hb
    have h1 : leNat l % (2 ^ (8 * l.length) * 256) = leNat l := Nat.mod_eq_of_lt (by nlinarith)
    have h2 : b.toNat % (2 ^ (8 * l.length) * 256) = b.toNat := Nat.mod_eq_of_lt (by nlinarith)
    rw [hN, h1, h2, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by nlinarith), Nat.lor_comm, ← Nat.shiftLeft_eq,
      ← Nat.shiftLeft_add_eq_or_of_lt (by simpa using hbt), Nat.shiftLeft_eq]
    simp only [leNat]
    ring


/-- Big-endian folding is the little-endian value of the reversed octets. -/
theorem foldl_be (l : List U8) :
    l.foldl (fun acc b => acc * 256 + b.val) 0 = leNat (l.map U8.bv).reverse := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    rw [List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, List.map_append, List.map_cons, List.map_nil,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, leNat]
    have hv : b.bv.toNat = b.val := rfl
    rw [hv]; ring

/-- RFC 9113 section 6.7: the engine's 64-bit key of a PING's opaque data
is the spec's `pingKey` of the same eight octets (big-endian). -/
theorem from_be_bytes_key (d : Array U8 8#usize) :
    (core.num.U64.from_be_bytes d).val = Interface.pingKey (d.val.map octet) := by
  have hl : (core.num.U64.from_be_bytes d).val = leNat (d.val.map U8.bv).reverse := by
    show (core.num.U64.from_be_bytes d).bv.toNat = _
    simp only [core.num.U64.from_be_bytes, BitVec.fromBEBytes]
    rw [← fromLEBytes_toNat]; rfl
  rw [hl, ← foldl_be]
  simp only [Interface.pingKey, Http2.beNat, Wire.beNat, List.map_map, List.foldl_map]
  congr 1
  funext acc b
  have hb := b.hBounds
  show acc * 256 + b.val = acc * 256 + (UInt8.ofNat b.val).toNat
  simp

#print axioms from_be_bytes_key

end Http2EnginePing

module

public import JsonProtoSpec.Base64
public import SimdSpec.Lanes
import all JsonProtoSpec.Base64

@[expose] public section

namespace JsonProtoSpec.Base64.Simd

open SimdSpec

/-- The ASCII offset chosen by the reduced encoding index. -/
def symbolOffsets : Lanes 16 :=
  #v[65#8, 71, 252, 252, 252, 252, 252, 252, 252, 252, 252, 252, 239, 32, 0, 0]

/-- The low-nibble accept masks, indexed before intersecting with the high class. -/
def lowClasses : Lanes 16 :=
  #v[0x31#8, 0x30, 0x30, 0x30, 0x30, 0x30, 0x30, 0x30,
    0x30, 0x30, 0x38, 0x3a, 0x3a, 0x2a, 0x3a, 0x3c]

/-- The high-nibble accept masks. -/
def highClasses : Lanes 16 :=
  #v[0x20#8, 0x20, 0x10, 0x08, 0x01, 0x02, 0x01, 0x06,
    0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20]

/-- The high-nibble offsets for decoding alphabet bytes. -/
def decodeOffsets : Lanes 16 :=
  #v[0#8, 0, 17, 4, 191, 191, 185, 185, 0, 0, 0, 0, 0, 0, 0, 0]

/-- A byte shuffle within a single 16-lane table uses the low nibble as its index. -/
def lookup (table : Lanes 16) (index : BitVec 8) : BitVec 8 :=
  table.getD (index &&& 15#8).toNat 0#8

/-- The nibble shared by the decoder's two high-nibble lookups. -/
def highNibble (byte : BitVec 8) : BitVec 8 := (byte >>> 4) &&& 15#8

/-- The per-lane index for the ASCII offset table. -/
def offsetIndex (sextet : BitVec 8) : BitVec 8 :=
  BitVec.ofNat 8 (sextet.toNat - 51) - (if 25 < sextet then 255#8 else 0#8)

/-- The encoding arithmetic performed on one SIMD lane. -/
def symbolLane (sextet : BitVec 8) : BitVec 8 :=
  sextet + lookup symbolOffsets (offsetIndex sextet)

/-- The decoder class byte is the intersection of two nibble masks. -/
def classLane (byte : BitVec 8) : BitVec 8 :=
  lookup lowClasses byte &&& lookup highClasses (highNibble byte)

/-- The candidate decoding value before the class check. -/
def candidateLane (byte : BitVec 8) : BitVec 8 :=
  (byte + lookup decodeOffsets (highNibble byte)) +
    ((if byte = 95 then 255#8 else 0#8) &&& 33)

/-- The SIMD symbol computation agrees with the RFC alphabet on sextets. -/
theorem symbolLane_refines (sextet : BitVec 8) :
    sextet.toNat < 64 → (symbolLane sextet).toNat = symbol sextet.toNat := by
  revert sextet
  decide

/-- A zero class is exactly an alphabet octet. The comparison is the same
one used with the translated reverse table and its invalid sentinel. -/
theorem classLane_refines (byte : BitVec 8) :
    classLane byte = 0 ↔ (digit byte.toNat).getD 255 < 64 := by
  revert byte
  decide

/-- The candidate is the RFC digit for every octet whose class is zero. -/
theorem candidateLane_refines (byte : BitVec 8) :
    classLane byte = 0 → digit byte.toNat = some (candidateLane byte).toNat := by
  revert byte
  decide

/-- The value of a lane of the basic shuffle in one register. -/
theorem shuffle_lane (table index : Lanes 16) (i : Nat) (hi : i < 16) :
    (Lanes.shuffle table index)[i] = lookup table index[i] := by
  simp only [Lanes.shuffle, Vector.getElem_ofFn, lookup, Fin.getElem_fin,
    Nat.div_eq_of_lt hi, Nat.zero_mul, Nat.zero_add]

/-- Encode all sextets using lane operations and the offset table. -/
def symbols (sextets : Lanes 16) : Lanes 16 :=
  let reduced := Lanes.sub (Lanes.subs sextets (Lanes.splat 16 51))
    (Lanes.lt (Lanes.splat 16 25) sextets)
  Lanes.add sextets (Lanes.shuffle symbolOffsets reduced)

/-- Each lane of the vector encoding circuit is the scalar circuit. -/
theorem symbols_lane (sextets : Lanes 16) (i : Nat) (hi : i < 16) :
    (symbols sextets)[i] = symbolLane sextets[i] := by
  simp only [symbols, Lanes.add, Vector.getElem_ofFn, Fin.getElem_fin, shuffle_lane,
    Lanes.sub, Lanes.subs, Lanes.splat, Vector.getElem_replicate, Lanes.lt, symbolLane, offsetIndex]
  rfl

/-- Compute the class of each octet from the original lanes and their high nibbles. -/
def classes (text high : Lanes 16) : Lanes 16 :=
  Lanes.and (Lanes.shuffle lowClasses text) (Lanes.shuffle highClasses high)

/-- At the correct high nibble, the vector class is the scalar class. -/
theorem classes_lane (text high : Lanes 16) (i : Nat) (hi : i < 16)
    (nibble : high[i] = highNibble text[i]) :
    (classes text high)[i] = classLane text[i] := by
  simp only [classes, Lanes.and, Vector.getElem_ofFn, Fin.getElem_fin, shuffle_lane, classLane, nibble]

/-- Compute the candidate sextets without checking their classes. -/
def candidates (text high : Lanes 16) : Lanes 16 :=
  let offsets := Lanes.shuffle decodeOffsets high
  let underscore := Lanes.and (Lanes.eq text (Lanes.splat 16 95)) (Lanes.splat 16 33)
  Lanes.add (Lanes.add text offsets) underscore

/-- At the correct high nibble, the vector candidate is the scalar candidate. -/
theorem candidates_lane (text high : Lanes 16) (i : Nat) (hi : i < 16)
    (nibble : high[i] = highNibble text[i]) :
    (candidates text high)[i] = candidateLane text[i] := by
  simp only [candidates, Lanes.add, Lanes.and, Lanes.eq, Lanes.splat, Vector.getElem_ofFn,
    Fin.getElem_fin, Vector.getElem_replicate, shuffle_lane, candidateLane, nibble]

end JsonProtoSpec.Base64.Simd

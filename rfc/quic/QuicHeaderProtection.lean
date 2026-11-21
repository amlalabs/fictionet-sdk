import QuicPacketRules

/-!
# Header protection undoes itself (RFC 9001 5.4)

RFC 9001 5.4.1 gives one procedure for applying header protection
(`hpApply`, Figure 6) and says removal "only differs in the order in which
the packet number length (pn_length) is determined" (`hpRemove`). This file
proves that the two are inverse for every mask, so a receiver recovers the
exact header a sender protected:

* `hpRemove_hpApply`: removing protection with the mask that applied it
  gives back the unprotected packet;
* `hpSample_hpApply`: the sample (5.4.2, 4 bytes past the start of the
  Packet Number field) is the same before and after protection, so the
  receiver computes the sender's mask;
* `hpUnprotect_of_protected`: hence a packet a sender protected
  (`HpProtected`) is unprotected (`hpUnprotect`) to its image, for any
  header protection primitives;
* header protection changes only the low bits of the first byte and the
  Packet Number field (`getElem?_hpApply`), keeps the Header Form and the
  Fixed Bit (`isLong_hpApply`, `fixedBit_hpApply`) and the length.
-/

namespace QuicSpec.HeaderProtection

open QuicSpec

/-! ## XOR at an offset -/

theorem length_xorAt (pkt : Bytes) (s : Nat) (m : Bytes) : (xorAt pkt s m).length = pkt.length := by
  simp [xorAt]

theorem getElem?_xorAt (pkt : Bytes) (s : Nat) (m : Bytes) (i : Nat) :
    (xorAt pkt s m)[i]? =
      pkt[i]?.map (fun b => if s ≤ i ∧ i < s + m.length then b ^^^ m.getD (i - s) 0 else b) := by
  simp [xorAt, List.getElem?_mapIdx]

/-- Outside the XORed range nothing changes. -/
theorem getElem?_xorAt_out {pkt : Bytes} {s : Nat} {m : Bytes} {i : Nat}
    (h : i < s ∨ s + m.length ≤ i) : (xorAt pkt s m)[i]? = pkt[i]? := by
  rw [getElem?_xorAt]
  cases pkt[i]? with
  | none => rfl
  | some b =>
    simp only [Option.map_some]
    rw [ite_eq_right_iff.mpr (fun h' => absurd h' (by omega))]

theorem xor_xor_cancel (a b : UInt8) : a ^^^ b ^^^ b = a := by
  simp [UInt8.xor_assoc]

/-- XORing the same bytes twice at the same place gives back the packet. -/
theorem xorAt_xorAt (pkt : Bytes) (s : Nat) (m : Bytes) : xorAt (xorAt pkt s m) s m = pkt := by
  apply List.ext_getElem?
  intro i
  rw [getElem?_xorAt, getElem?_xorAt]
  cases pkt[i]? with
  | none => rfl
  | some b =>
    simp only [Option.map_some]
    split <;> simp [xor_xor_cancel]

theorem xorAt_comm (pkt : Bytes) (s t : Nat) (m n : Bytes) :
    xorAt (xorAt pkt s m) t n = xorAt (xorAt pkt t n) s m := by
  apply List.ext_getElem?
  intro i
  rw [getElem?_xorAt, getElem?_xorAt, getElem?_xorAt, getElem?_xorAt]
  cases pkt[i]? with
  | none => rfl
  | some b =>
    simp only [Option.map_some, Option.some.injEq]
    split <;> split <;> ac_rfl

/-- The first byte after XORing one byte at offset 0. -/
theorem headD_xorAt_zero (pkt : Bytes) (x : UInt8) (h : pkt ≠ []) :
    (xorAt pkt 0 [x]).headD 0 = pkt.headD 0 ^^^ x := by
  cases pkt with
  | nil => exact absurd rfl h
  | cons b rest =>
    have := getElem?_xorAt (b :: rest) 0 [x] 0
    simp only [List.getElem?_cons_zero, Option.map_some, List.length_singleton] at this
    rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, this]
    simp

/-- An XOR that starts past the first byte keeps it. -/
theorem headD_xorAt_pos (pkt : Bytes) (s : Nat) (m : Bytes) (h : 0 < s) :
    (xorAt pkt s m).headD 0 = pkt.headD 0 := by
  rw [List.headD_eq_head?_getD, List.headD_eq_head?_getD, List.head?_eq_getElem?,
    List.head?_eq_getElem?, getElem?_xorAt_out (by omega)]

/-! ## Bits of the first byte -/

/-- 5.4.1: the masked bits of the first byte are among the low five. -/
theorem byte0Mask_high (long : Bool) (a b : UInt8) :
    (a ^^^ (b &&& hpByte0Mask long)) &&& 0xe0 = a &&& 0xe0 := by
  apply UInt8.toBitVec_inj.mp
  cases long <;>
  · simp only [hpByte0Mask, UInt8.toBitVec_and, UInt8.toBitVec_xor]
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_xor]
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    all_goals simp

/-- 5.4.1: the Packet Number Length bits are masked; XORing the same mask
bits twice gives them back. -/
theorem byte0Mask_pnLen (long : Bool) (a b : UInt8) :
    (a ^^^ (b &&& hpByte0Mask long)) &&& 0x80 = a &&& 0x80 := by
  have := byte0Mask_high long a b
  have h : ∀ x : UInt8, x &&& 0x80 = (x &&& 0xe0) &&& 0x80 := by
    intro x
    rw [UInt8.and_assoc]
    rfl
  rw [h, this, ← h]

/-- Dividing by `2 ^ k` reads only bits `k` to 7, so masking with a `c` that
keeps those bits does not change it. -/
theorem div_and {a c : UInt8} {k : Nat} (hc : ∀ j, k ≤ j → j < 8 → c.toNat.testBit j = true) :
    a.toNat / 2 ^ k = (a &&& c).toNat / 2 ^ k := by
  rw [UInt8.toNat_and]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_and]
  by_cases hj : j + k < 8
  · simp [hc (j + k) (by omega) hj]
  · have : a.toNat.testBit (j + k) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [this]

theorem toNat_div_of_and {a b c : UInt8} (h : a &&& c = b &&& c) {k : Nat}
    (hc : ∀ j, k ≤ j → j < 8 → c.toNat.testBit j = true) : a.toNat / 2 ^ k = b.toNat / 2 ^ k := by
  rw [div_and hc, div_and (a := b) hc, h]

theorem e0_bits : ∀ j, 5 ≤ j → j < 8 → (0xe0 : UInt8).toNat.testBit j = true := by
  intro j h1 h2
  obtain rfl | rfl | rfl : j = 5 ∨ j = 6 ∨ j = 7 := by omega
  all_goals decide

theorem f0_bits : ∀ j, 4 ≤ j → j < 8 → (0xf0 : UInt8).toNat.testBit j = true := by
  intro j h1 h2
  obtain rfl | rfl | rfl | rfl : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  all_goals decide

/-- 5.4.1: for a long header only the low four bits of the first byte are
masked. -/
theorem byte0Mask_long_high (a b : UInt8) : (a ^^^ (b &&& hpByte0Mask true)) &&& 0xf0 = a &&& 0xf0 := by
  apply UInt8.toBitVec_inj.mp
  simp only [hpByte0Mask, ite_true, UInt8.toBitVec_and, UInt8.toBitVec_xor]
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_xor]
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  all_goals simp

/-! ## Removal inverts application -/

/-- RFC 9001 5.4.1: removing header protection with the mask that applied it
gives back the unprotected packet, whatever the mask, when the Packet Number
field does not start at the first byte (it starts after the connection IDs,
5.4.2). -/
theorem hpRemove_hpApply (mask : Bytes) {pnOff : Nat} (img : Bytes) (h : 0 < pnOff) :
    hpRemove mask pnOff (hpApply mask pnOff img) = img := by
  cases img with
  | nil => simp [hpRemove, hpApply, xorAt]
  | cons b rest =>
    -- The bits applied to byte 0 and to the Packet Number field.
    let long := b &&& 0x80 == 0x80
    let x := (mask.getD 0 0) &&& hpByte0Mask long
    let pnBytes := (mask.drop 1).take ((b &&& 0x03).toNat + 1)
    have happly : hpApply mask pnOff (b :: rest) = xorAt (xorAt (b :: rest) 0 [x]) pnOff pnBytes := by
      simp [hpApply, long, x, pnBytes]
    have hne : xorAt (b :: rest) 0 [x] ≠ [] := by
      intro e
      have := congrArg List.length e
      simp [length_xorAt] at this
    have head1 : (hpApply mask pnOff (b :: rest)).headD 0 = b ^^^ x := by
      rw [happly, headD_xorAt_pos _ _ _ h, headD_xorAt_zero _ _ (by simp)]
      rfl
    have hlong : ((b ^^^ x) &&& 0x80 == 0x80) = long := by
      simp only [x, long]
      rw [byte0Mask_pnLen]
    unfold hpRemove
    simp only
    rw [head1, hlong]
    -- First undo byte 0.
    have step1 : xorAt (hpApply mask pnOff (b :: rest)) 0 [x] = xorAt (b :: rest) pnOff pnBytes := by
      rw [happly, xorAt_comm, xorAt_xorAt]
    show xorAt (xorAt (hpApply mask pnOff (b :: rest)) 0 [x]) pnOff
        ((mask.drop 1).take (((xorAt (hpApply mask pnOff (b :: rest)) 0 [x]).headD 0 &&& 0x03).toNat + 1)) =
      b :: rest
    rw [step1, headD_xorAt_pos _ _ _ h]
    exact xorAt_xorAt _ _ _

/-- What header protection changes: byte 0 and the Packet Number field, at
most 4 bytes from `pnOff`. -/
theorem getElem?_hpApply (mask : Bytes) (pnOff : Nat) (img : Bytes) {i : Nat} (h0 : i ≠ 0)
    (h : i < pnOff ∨ pnOff + 4 ≤ i) : (hpApply mask pnOff img)[i]? = img[i]? := by
  unfold hpApply
  simp only
  rw [getElem?_xorAt_out, getElem?_xorAt_out (by simp; omega)]
  have : ((mask.drop 1).take (((img.headD 0) &&& 0x03).toNat + 1)).length ≤ 4 := by
    simp only [List.length_take]
    have : ((img.headD 0) &&& 0x03).toNat ≤ 3 := by
      rw [UInt8.toNat_and]
      exact Nat.le_trans Nat.and_le_right (by decide)
    omega
  omega

theorem length_hpApply (mask : Bytes) (pnOff : Nat) (img : Bytes) :
    (hpApply mask pnOff img).length = img.length := by
  simp [hpApply, length_xorAt]

/-- 5.4.2: the sample starts 4 bytes after the start of the Packet Number
field, past every byte header protection changes, so it is the same in the
protected and the unprotected packet. -/
theorem hpSample_hpApply (mask : Bytes) (pnOff : Nat) (img : Bytes) :
    hpSample pnOff (hpApply mask pnOff img) = hpSample pnOff img := by
  unfold hpSample
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take, List.getElem?_take, List.getElem?_drop, List.getElem?_drop,
    getElem?_hpApply _ _ _ (by omega) (by omega)]

/-- The first byte of a protected packet keeps its top three bits (Header
Form, Fixed Bit, and Long Packet Type high bit or Spin Bit). -/
theorem headD_hpApply_high (mask : Bytes) (pnOff : Nat) (img : Bytes) (h : 0 < pnOff) :
    (hpApply mask pnOff img).headD 0 &&& 0xe0 = img.headD 0 &&& 0xe0 := by
  cases img with
  | nil => simp [hpApply, xorAt]
  | cons b rest =>
    unfold hpApply
    simp only
    rw [headD_xorAt_pos _ _ _ h, headD_xorAt_zero _ _ (by simp)]
    exact byte0Mask_high _ _ _

theorem byte0_hpApply_div (mask : Bytes) (pnOff : Nat) (img : Bytes) (h : 0 < pnOff) (k : Nat)
    (hk : 5 ≤ k) (hk8 : k ≤ 8) : byte0 (hpApply mask pnOff img) / 2 ^ k = byte0 img / 2 ^ k :=
  toNat_div_of_and (headD_hpApply_high mask pnOff img h)
    (fun j h1 h2 => e0_bits j (by omega) h2)

/-- 17.2, 17.3: header protection keeps the Header Form bit. -/
theorem isLong_hpApply (mask : Bytes) (pnOff : Nat) (img : Bytes) (h : 0 < pnOff) :
    IsLong (hpApply mask pnOff img) ↔ IsLong img := by
  unfold IsLong
  have := byte0_hpApply_div mask pnOff img h 7 (by decide) (by decide)
  simp only [show (2 : Nat) ^ 7 = 128 by rfl] at this
  rw [this]

/-- 17.2, 17.3: header protection keeps the Fixed Bit. -/
theorem fixedBit_hpApply (mask : Bytes) (pnOff : Nat) (img : Bytes) (h : 0 < pnOff) :
    FixedBit (hpApply mask pnOff img) ↔ FixedBit img := by
  unfold FixedBit
  have := byte0_hpApply_div mask pnOff img h 6 (by decide) (by decide)
  simp only [show (2 : Nat) ^ 6 = 64 by rfl] at this
  rw [this]

/-- 17.2: header protection keeps the Long Packet Type bits of a long
header. -/
theorem longType_hpApply (mask : Bytes) (pnOff : Nat) (img : Bytes) (h : 0 < pnOff)
    (long : IsLong img) : byte0 (hpApply mask pnOff img) / 16 = byte0 img / 16 := by
  cases img with
  | nil => simp [IsLong, byte0] at long
  | cons b rest =>
    have hb : (b &&& 0x80 == 0x80) = true := by
      simp only [IsLong, byte0, List.headD_cons] at long
      have : b.toNat / 2 ^ 7 = (b &&& 0x80).toNat / 2 ^ 7 :=
        div_and (fun j h1 h2 => by obtain rfl : j = 7 := (by omega); decide)
      have hlt : (b &&& 0x80).toNat ≤ 128 := by
        rw [UInt8.toNat_and]; exact Nat.le_trans Nat.and_le_right (by decide)
      have h128 : (b &&& 0x80).toNat = 128 := by
        simp only [show (2 : Nat) ^ 7 = 128 by rfl] at this; omega
      simp only [beq_iff_eq]
      exact UInt8.toNat_inj.mp h128
    have head : (hpApply mask pnOff (b :: rest)).headD 0 = b ^^^ (mask.getD 0 0 &&& hpByte0Mask true) := by
      unfold hpApply
      simp only [List.headD_cons]
      rw [headD_xorAt_pos _ _ _ h, headD_xorAt_zero _ _ (by simp), hb]
      rfl
    unfold byte0
    rw [head]
    exact toNat_div_of_and (k := 4) (byte0Mask_long_high _ _) f0_bits

/-- Removing header protection also keeps the top three bits of the first
byte. -/
theorem headD_hpRemove_high (mask : Bytes) (pnOff : Nat) (wire : Bytes) (h : 0 < pnOff) :
    (hpRemove mask pnOff wire).headD 0 &&& 0xe0 = wire.headD 0 &&& 0xe0 := by
  cases wire with
  | nil => simp [hpRemove, xorAt]
  | cons b rest =>
    unfold hpRemove
    simp only
    rw [headD_xorAt_pos _ _ _ h, headD_xorAt_zero _ _ (by simp)]
    exact byte0Mask_high _ _ _

/-- 17.2, 17.3: removing header protection keeps the Header Form bit. -/
theorem isLong_hpRemove (mask : Bytes) (pnOff : Nat) (wire : Bytes) (h : 0 < pnOff) :
    IsLong (hpRemove mask pnOff wire) ↔ IsLong wire := by
  unfold IsLong
  have := toNat_div_of_and (k := 7) (headD_hpRemove_high mask pnOff wire h)
    (fun j h1 h2 => e0_bits j (by omega) h2)
  simp only [show (2 : Nat) ^ 7 = 128 by rfl] at this
  unfold byte0
  rw [this]

/-- RFC 9001 5.4: a receiver that removes header protection from a packet a
sender protected (`HpProtected`), with the same primitives and key, gets
back the sender's unprotected packet. -/
theorem hpUnprotect_of_protected {P : HpPrims} {pt : PacketType} {suite : Aead} {key : Bytes}
    {pnOff : Nat} {image wire : Bytes} (prot : HpProtected P pt suite key pnOff image wire)
    (h : 0 < pnOff) : hpUnprotect P (hpCipherFor pt suite) key pnOff wire = image := by
  obtain ⟨-, -, rfl⟩ := prot
  unfold hpUnprotect
  rw [hpSample_hpApply, hpRemove_hpApply _ _ h]

#print axioms hpRemove_hpApply
#print axioms hpSample_hpApply
#print axioms hpUnprotect_of_protected
#print axioms isLong_hpApply
#print axioms fixedBit_hpApply
#print axioms longType_hpApply
#print axioms isLong_hpRemove

end QuicSpec.HeaderProtection

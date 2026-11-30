import Qpack.Facts.DecodeTable
import Qpack.Spec.Decode

section

set_option autoImplicit false

/-!
# QPACK wire format: encoding then decoding, acceptance, one meaning

Properties of the wire rules of RFC 9204 Sections 4.1 to 4.5 as `QpackProtoSpec`
states them, proved from those definitions alone.

* Round trip. The shortest encoders of the spec (`intEncode`, `strEncode`,
  `EncoderInstr.encode`, `DecoderInstr.encode`, `Rep.encode`, `encodePrefix`)
  read back, followed by any octets, as the value they encode, under every
  decoder's `Limits` for every value a QPACK decoder must accept (integers
  below 2^62, Section 4.1.1), with either Huffman choice.
* Acceptance. What the readers accept is exactly a representation in the
  sense of RFC 7541 Section 5.1 (`PrefixInt.Represents`, the prefix-int
  spec's own grammar) within the limits, followed by the octets the reader
  leaves.
* One meaning. A byte string that encodes an instruction or a representation
  under some limits encodes that same one under every limits that accept it:
  `EncoderInstrOctets`, `DecoderInstrOctets` and `RepOctets` are functional.
-/

namespace Qpack.Properties

/-! ## Integers (Section 4.1.1, RFC 7541 Section 5.1) -/

theorem toNat_toUInt8 {x : Nat} (h : x < 256) : x.toUInt8.toNat = x := by
  simp [Nat.toUInt8, Nat.mod_eq_of_lt h]

/-- `hi` holds the bits above an `n`-bit prefix, so it leaves room for the
prefix below 256. -/
theorem hi_room {n hi : Nat} (hn : n ≤ 8) (hhi : hi % 2 ^ n = 0) (hlt : hi < 256) :
    hi + 2 ^ n ≤ 256 := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Nat.reducePow] at hhi ⊢ <;> omega

/-- The value bits of the first octet of `intEncode`. -/
theorem prefix_bits {n hi p : Nat} (hhi : hi % 2 ^ n = 0) (hp : p < 2 ^ n) :
    (hi + p) % 2 ^ n = p := by
  rw [Nat.add_mod, hhi, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hp]

/-- The first octet `intEncode` writes. -/
def intHead (n hi v : Nat) : UInt8 := (hi + min v (2 ^ n - 1)).toUInt8

/-- The continuation octets `intEncode` writes. -/
def intTail (n v : Nat) : Bytes :=
  if v < 2 ^ n - 1 then [] else PrefixInt.contEncode (v - (2 ^ n - 1))

theorem intEncode_eq (n hi v : Nat) : intEncode n hi v = intHead n hi v :: intTail n v := by
  unfold intEncode intHead intTail
  split
  · rename_i h; rw [Nat.min_eq_left (Nat.le_of_lt h)]
  · rename_i h; rw [Nat.min_eq_right (by omega)]

theorem intHead_toNat {n hi v : Nat} (hn8 : n ≤ 8) (hhi : hi % 2 ^ n = 0)
    (hlt : hi < 256) : (intHead n hi v).toNat = hi + min v (2 ^ n - 1) := by
  have room := hi_room hn8 hhi hlt
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  unfold intHead
  exact toNat_toUInt8 (by omega)

/-- Integers past the 62-bit floor need at most nine continuation octets. -/
theorem contEncode_length_lt (i k : Nat) (h : i < 128 ^ (k + 1)) :
    (PrefixInt.contEncode i).length ≤ k + 1 := by
  induction k generalizing i with
  | zero =>
    rw [PrefixInt.contEncode_of_lt (by simpa using h)]; simp
  | succ k ih =>
    by_cases hi : i < 128
    · rw [PrefixInt.contEncode_of_lt hi]; simp
    · rw [PrefixInt.contEncode_of_ge (by omega), List.length_cons]
      have : i / 128 < 128 ^ (k + 1) := by
        rw [Nat.div_lt_iff_lt_mul (by decide)]
        calc i < 128 ^ (k + 1 + 1) := h
          _ = 128 ^ (k + 1) * 128 := by rw [Nat.pow_succ]
      have := ih (i / 128) this
      omega

/-- Encoding then decoding an integer: whatever follows is left unread. -/
theorem readInt_intEncode (lim : Limits) (u : IntUse) {n hi v : Nat} (rest : Bytes)
    (hn8 : n ≤ 8) (hhi : hi % 2 ^ n = 0) (hlt : hi < 256)
    (hv : v ≤ lim.maxValue u) (ho : (intTail n v).length ≤ lim.maxOctets u) :
    readInt lim u n (intHead n hi v) (intTail n v ++ rest) = .ok (v, rest) := by
  have head := intHead_toNat (v := v) hn8 hhi hlt
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  unfold readInt
  simp only [head]
  by_cases small : v < 2 ^ n - 1
  · have hmin : min v (2 ^ n - 1) = v := Nat.min_eq_left (Nat.le_of_lt small)
    rw [hmin, prefix_bits hhi (by omega), ite_eq_left small]
    simp [intTail, small]
  · have hmin : min v (2 ^ n - 1) = 2 ^ n - 1 := Nat.min_eq_right (by omega)
    rw [hmin, prefix_bits hhi (by omega), ite_eq_right (Nat.lt_irrefl _)]
    simp only [intTail, small, ite_false] at ho ⊢
    obtain ⟨cont, value⟩ := PrefixInt.contEncode_spec (v - (2 ^ n - 1))
    unfold readIntCont
    rw [PrefixInt.readCont_complete (lim.forUse u) _ _ _ _ _ cont
      (by simp only [Limits.forUse]; omega)
      (by simp only [Limits.forUse, value, Nat.pow_zero, Nat.mul_one]; omega)]
    simp only [value, Nat.pow_zero, Nat.mul_one]
    congr 2
    omega

/-- Section 4.1.1: every value below 2^62 fits every QPACK decoder's limits. -/
theorem intTail_floor (lim : Limits) (u : IntUse) {n v : Nat} (hv : v < 2 ^ 62) :
    v ≤ lim.maxValue u ∧ (intTail n v).length ≤ lim.maxOctets u := by
  refine ⟨by have := lim.value_floor u; omega, ?_⟩
  have := lim.octets_floor u
  unfold intTail
  split
  · simp
  · have : v - (2 ^ n - 1) < 128 ^ (8 + 1) := by
      have : (2 : Nat) ^ 62 ≤ 128 ^ 9 := by decide
      omega
    have := contEncode_length_lt _ 8 this
    omega

/-- An integer fits a decoder's limits for one use. -/
def IntFits (lim : Limits) (u : IntUse) (n v : Nat) : Prop :=
  v ≤ lim.maxValue u ∧ (intTail n v).length ≤ lim.maxOctets u

/-- Section 4.1.1: every integer below 2^62 fits every QPACK decoder. -/
theorem intFits_floor (lim : Limits) (u : IntUse) (n : Nat) {v : Nat} (hv : v < 2 ^ 62) :
    IntFits lim u n v := intTail_floor lim u hv

/-! ## String literals (Section 4.1.2, RFC 7541 Section 5.2) -/

/-- The octets after a string literal's length: the string, or its Huffman
encoding. -/
def strData (huff : Bool) (s : Bytes) : Bytes := if huff then huffmanEncode s else s

/-- A string literal with an `N`-bit prefix fits a decoder's limits. -/
def StrFits (lim : Limits) (N : Nat) (huff : Bool) (s : Bytes) : Prop :=
  (strData huff s).length ≤ lim.maxStringLength ∧
    IntFits lim .stringLength (N - 1) (strData huff s).length

theorem huffmanDecode_huffmanEncode (s : Bytes) : huffmanDecode (huffmanEncode s) = some s :=
  (huffmanDecode_iff _ _).mpr
    ((Fictionet.Spec.Huffman.huffmanDecodesTo_iff_encodeHuffman _ _).mpr rfl)

/-- The first octet of a string literal: the bits above, the H bit, and the
length's prefix bits. -/
theorem str_flag {N hi : Nat} (huff : Bool) (m : Nat) (hN : 2 ≤ N) (hN8 : N ≤ 8)
    (hhi : hi % 2 ^ N = 0) (hm : m < 2 ^ (N - 1)) :
    ((hi + (if huff then 2 ^ (N - 1) else 0) + m) / 2 ^ (N - 1) % 2 == 1) = huff := by
  obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hhi
  have : N = 2 ∨ N = 3 ∨ N = 4 ∨ N = 5 ∨ N = 6 ∨ N = 7 ∨ N = 8 := by omega
  cases huff <;> rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hm ⊢ <;> omega

theorem strEncode_eq (N hi : Nat) (huff : Bool) (s : Bytes) :
    strEncode N hi huff s =
      intHead (N - 1) (hi + (if huff then 2 ^ (N - 1) else 0)) (strData huff s).length ::
        (intTail (N - 1) (strData huff s).length ++ strData huff s) := by
  simp only [strEncode, strData, intEncode_eq, List.cons_append]

/-- Encoding then decoding a string literal, Huffman or not. -/
theorem readStr_strEncode (lim : Limits) {N hi : Nat} {huff : Bool} {s : Bytes} (rest : Bytes)
    (hN : 2 ≤ N) (hN8 : N ≤ 8) (hhi : hi % 2 ^ N = 0) (hlt : hi < 256) (fits : StrFits lim N huff s) :
    ∃ b0 r, strEncode N hi huff s ++ rest = b0 :: r ∧ readStr lim N b0 r = .ok (s, rest) ∧
      b0.toNat = hi + (if huff then 2 ^ (N - 1) else 0) +
        min (strData huff s).length (2 ^ (N - 1) - 1) := by
  have room := hi_room hN8 hhi hlt
  have hpow : 2 ^ N = 2 * 2 ^ (N - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hhi' : (hi + (if huff then 2 ^ (N - 1) else 0)) % 2 ^ (N - 1) = 0 := by
    obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hhi
    rw [hpow, Nat.mul_assoc, Nat.mul_left_comm]
    split <;> simp [Nat.mul_mod_right]
  have hlt' : hi + (if huff then 2 ^ (N - 1) else 0) < 256 := by split <;> omega
  have head := intHead_toNat (v := (strData huff s).length) (by omega : N - 1 ≤ 8) hhi' hlt'
  refine ⟨_, _, by rw [strEncode_eq, List.cons_append], ?_, by rw [head]⟩
  unfold readStr
  have hm : min (strData huff s).length (2 ^ (N - 1) - 1) < 2 ^ (N - 1) := by
    have : 1 ≤ 2 ^ (N - 1) := Nat.one_le_two_pow
    omega
  simp only [head]
  rw [str_flag huff _ hN hN8 hhi hm, List.append_assoc,
    readInt_intEncode lim .stringLength _ (by omega) hhi' hlt' fits.2.1 fits.2.2]
  simp only
  rw [ite_eq_right (by have := fits.1; omega), ite_eq_right (by simp),
    List.take_left' rfl, List.drop_left' rfl]
  cases huff
  · simp [strData]
  · simp [strData, huffmanDecode_huffmanEncode]

theorem readStr8_strEncode (lim : Limits) {huff : Bool} {s : Bytes} (rest : Bytes)
    (fits : StrFits lim 8 huff s) : readStr8 lim (strEncode 8 0 huff s ++ rest) = .ok (s, rest) := by
  obtain ⟨b0, r, he, hr, -⟩ := readStr_strEncode lim rest (hi := 0) (by decide) (by decide) (by decide)
    (by decide) fits
  rw [he]
  exact hr

/-! ## Encoder instructions (Section 4.3) -/

/-- The integers and strings of an encoder instruction fit a decoder's
limits, with Huffman choices `h1` and `h2`. -/
def EncoderFits (lim : Limits) (h1 h2 : Bool) : EncoderInstr → Prop
  | .setCapacity c => IntFits lim .capacity 5 c
  | .insertNameRef (.static i) v => IntFits lim .nameIndex 6 i ∧ StrFits lim 8 h1 v
  | .insertNameRef (.dynamic i) v => IntFits lim .nameIndex 6 i ∧ StrFits lim 8 h1 v
  | .insertLiteral n v => StrFits lim 6 h1 n ∧ StrFits lim 8 h2 v
  | .duplicate r => IntFits lim .duplicateIndex 5 r

theorem parseEncoderInstr_encode (lim : Limits) (i : EncoderInstr) (h1 h2 : Bool) (rest : Bytes)
    (fits : EncoderFits lim h1 h2 i) : parseEncoderInstr lim (i.encode h1 h2 ++ rest) = .ok (i, rest) := by
  cases i with
  | setCapacity c =>
    have hd := intHead_toNat (n := 5) (hi := 0x20) (v := c) (by decide) (by decide) (by decide)
    simp only [EncoderInstr.encode, intEncode_eq, List.cons_append, parseEncoderInstr]
    rw [hd, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      readInt_intEncode lim .capacity (n := 5) (hi := 0x20) rest (by decide) (by decide) (by decide) fits.1 fits.2]
  | duplicate r =>
    have hd := intHead_toNat (n := 5) (hi := 0) (v := r) (by decide) (by decide) (by decide)
    simp only [EncoderInstr.encode, intEncode_eq, List.cons_append, parseEncoderInstr]
    rw [hd, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      readInt_intEncode lim .duplicateIndex (n := 5) (hi := 0) rest (by decide) (by decide) (by decide) fits.1 fits.2]
  | insertNameRef ref v =>
    cases ref with
    | static i =>
      have hd := intHead_toNat (n := 6) (hi := 0xC0) (v := i) (by decide) (by decide) (by decide)
      simp only [EncoderInstr.encode, intEncode_eq, List.cons_append, parseEncoderInstr,
        List.append_assoc]
      rw [hd, ite_eq_left (by omega),
        readInt_intEncode lim .nameIndex (n := 6) (hi := 0xC0) _ (by decide) (by decide) (by decide) fits.1.1 fits.1.2]
      simp only [readStr8_strEncode lim rest fits.2]
      have : (0xC0 + min i 63) / 0x40 % 2 = 1 := by omega
      simp [this]
    | dynamic i =>
      have hd := intHead_toNat (n := 6) (hi := 0x80) (v := i) (by decide) (by decide) (by decide)
      simp only [EncoderInstr.encode, intEncode_eq, List.cons_append, parseEncoderInstr,
        List.append_assoc]
      rw [hd, ite_eq_left (by omega),
        readInt_intEncode lim .nameIndex (n := 6) (hi := 0x80) _ (by decide) (by decide) (by decide) fits.1.1 fits.1.2]
      simp only [readStr8_strEncode lim rest fits.2]
      have : (0x80 + min i 63) / 0x40 % 2 = 0 := by omega
      simp [this]
  | insertLiteral n v =>
    obtain ⟨b0, r, he, hr, hb⟩ := readStr_strEncode lim (strEncode 8 0 h2 v ++ rest)
      (N := 6) (hi := 0x40) (huff := h1) (s := n) (by decide) (by decide) (by decide) (by decide)
      fits.1
    simp only [EncoderInstr.encode, List.append_assoc, he, parseEncoderInstr]
    have hm : (if h1 = true then 2 ^ (6 - 1) else 0) ≤ 32 := by split <;> simp
    rw [hb, ite_eq_right (by omega), ite_eq_left (by omega), hr]
    simp only [readStr8_strEncode lim rest fits.2]

/-! ## Decoder instructions (Section 4.4) -/

/-- The integer of a decoder instruction fits a decoder's limits. -/
def DecoderFits (lim : Limits) : DecoderInstr → Prop
  | .sectionAck s => IntFits lim .streamId 7 s
  | .streamCancel s => IntFits lim .streamId 6 s
  | .insertCountIncrement k => IntFits lim .increment 6 k

theorem parseDecoderInstr_encode (lim : Limits) (i : DecoderInstr) (rest : Bytes)
    (fits : DecoderFits lim i) : parseDecoderInstr lim (i.encode ++ rest) = .ok (i, rest) := by
  cases i with
  | sectionAck sid =>
    have hd := intHead_toNat (n := 7) (hi := 0x80) (v := sid) (by decide) (by decide) (by decide)
    simp only [DecoderInstr.encode, intEncode_eq, List.cons_append, parseDecoderInstr]
    rw [hd, ite_eq_left (by omega),
      readInt_intEncode lim .streamId (n := 7) (hi := 0x80) rest (by decide) (by decide) (by decide) fits.1 fits.2]
  | streamCancel sid =>
    have hd := intHead_toNat (n := 6) (hi := 0x40) (v := sid) (by decide) (by decide) (by decide)
    simp only [DecoderInstr.encode, intEncode_eq, List.cons_append, parseDecoderInstr]
    rw [hd, ite_eq_right (by omega), ite_eq_left (by omega),
      readInt_intEncode lim .streamId (n := 6) (hi := 0x40) rest (by decide) (by decide) (by decide) fits.1 fits.2]
  | insertCountIncrement k =>
    have hd := intHead_toNat (n := 6) (hi := 0) (v := k) (by decide) (by decide) (by decide)
    simp only [DecoderInstr.encode, intEncode_eq, List.cons_append, parseDecoderInstr]
    rw [hd, ite_eq_right (by omega), ite_eq_right (by omega),
      readInt_intEncode lim .increment (n := 6) (hi := 0) rest (by decide) (by decide) (by decide) fits.1 fits.2]

/-! ## Field line representations (Section 4.5) -/

/-- The integers and strings of a representation fit a decoder's limits,
with Huffman choices `h1` and `h2`. -/
def RepFits (lim : Limits) (h1 h2 : Bool) : Rep → Prop
  | .indexed (.static i) => IntFits lim .fieldIndex 6 i
  | .indexed (.relative i) => IntFits lim .fieldIndex 6 i
  | .indexed (.postBase i) => IntFits lim .fieldIndex 4 i
  | .literalRef _ (.static i) v => IntFits lim .fieldIndex 4 i ∧ StrFits lim 8 h1 v
  | .literalRef _ (.relative i) v => IntFits lim .fieldIndex 4 i ∧ StrFits lim 8 h1 v
  | .literalRef _ (.postBase i) v => IntFits lim .fieldIndex 3 i ∧ StrFits lim 8 h1 v
  | .literal _ name v => StrFits lim 4 h1 name ∧ StrFits lim 8 h2 v

theorem bit_cases (b : Bool) (w : Nat) : bit b w = if b then w else 0 := rfl

theorem parseRep_encode (lim : Limits) (rep : Rep) (h1 h2 : Bool) (rest : Bytes)
    (fits : RepFits lim h1 h2 rep) : parseRep lim (rep.encode h1 h2 ++ rest) = .ok (rep, rest) := by
  cases rep with
  | indexed ref =>
    cases ref with
    | static i =>
      have hd := intHead_toNat (n := 6) (hi := 0xC0) (v := i) (by decide) (by decide) (by decide)
      simp only [Rep.encode, intEncode_eq, List.cons_append, parseRep]
      rw [hd, ite_eq_left (by omega), readInt_intEncode lim .fieldIndex (n := 6) (hi := 0xC0) rest
        (by decide) (by decide) (by decide) fits.1 fits.2]
      have : (0xC0 + min i 63) / 0x40 % 2 = 1 := by omega
      simp [this]
    | relative i =>
      have hd := intHead_toNat (n := 6) (hi := 0x80) (v := i) (by decide) (by decide) (by decide)
      simp only [Rep.encode, intEncode_eq, List.cons_append, parseRep]
      rw [hd, ite_eq_left (by omega), readInt_intEncode lim .fieldIndex (n := 6) (hi := 0x80) rest
        (by decide) (by decide) (by decide) fits.1 fits.2]
      have : (0x80 + min i 63) / 0x40 % 2 = 0 := by omega
      simp [this]
    | postBase i =>
      have hd := intHead_toNat (n := 4) (hi := 0x10) (v := i) (by decide) (by decide) (by decide)
      simp only [Rep.encode, intEncode_eq, List.cons_append, parseRep]
      rw [hd, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega), readInt_intEncode lim .fieldIndex (n := 4) (hi := 0x10) rest
        (by decide) (by decide) (by decide) fits.1 fits.2]
  | literalRef never ref v =>
    cases ref with
    | static i =>
      have hd := intHead_toNat (n := 4) (hi := 0x40 + bit never 0x20 + 0x10) (v := i) (by decide)
        (by cases never <;> decide) (by cases never <;> decide)
      have hb : bit never 0x20 ≤ 0x20 := by cases never <;> decide
      simp only [Rep.encode, intEncode_eq, List.cons_append, parseRep, List.append_assoc]
      rw [hd, ite_eq_right (by omega), ite_eq_left (by omega),
        readInt_intEncode lim .fieldIndex (n := 4) (hi := 0x40 + bit never 0x20 + 0x10) _
        (by decide) (by cases never <;> decide) (by cases never <;> decide) fits.1.1 fits.1.2]
      simp only [readStr8_strEncode lim rest fits.2]
      cases never <;> simp only [bit, Bool.false_eq_true, ↓reduceIte] <;>
        · have a : (0x40 + 0x20 + 0x10 + min i (2 ^ 4 - 1)) / 0x10 % 2 = 1 := by omega
          have b : (0x40 + 0 + 0x10 + min i (2 ^ 4 - 1)) / 0x10 % 2 = 1 := by omega
          have c : (0x40 + 0x20 + 0x10 + min i (2 ^ 4 - 1)) / 0x20 % 2 = 1 := by omega
          have d : (0x40 + 0 + 0x10 + min i (2 ^ 4 - 1)) / 0x20 % 2 = 0 := by omega
          simp_all
    | relative i =>
      have hd := intHead_toNat (n := 4) (hi := 0x40 + bit never 0x20) (v := i) (by decide)
        (by cases never <;> decide) (by cases never <;> decide)
      have hb : bit never 0x20 ≤ 0x20 := by cases never <;> decide
      simp only [Rep.encode, intEncode_eq, List.cons_append, parseRep, List.append_assoc]
      rw [hd, ite_eq_right (by omega), ite_eq_left (by omega),
        readInt_intEncode lim .fieldIndex (n := 4) (hi := 0x40 + bit never 0x20) _
        (by decide) (by cases never <;> decide) (by cases never <;> decide) fits.1.1 fits.1.2]
      simp only [readStr8_strEncode lim rest fits.2]
      cases never <;> simp only [bit, Bool.false_eq_true, ↓reduceIte] <;>
        · have a : (0x40 + 0x20 + min i (2 ^ 4 - 1)) / 0x10 % 2 = 0 := by omega
          have b : (0x40 + 0 + min i (2 ^ 4 - 1)) / 0x10 % 2 = 0 := by omega
          have c : (0x40 + 0x20 + min i (2 ^ 4 - 1)) / 0x20 % 2 = 1 := by omega
          have d : (0x40 + 0 + min i (2 ^ 4 - 1)) / 0x20 % 2 = 0 := by omega
          simp_all
    | postBase i =>
      have hd := intHead_toNat (n := 3) (hi := bit never 0x08) (v := i) (by decide)
        (by cases never <;> decide) (by cases never <;> decide)
      have hb : bit never 0x08 ≤ 0x08 := by cases never <;> decide
      simp only [Rep.encode, intEncode_eq, List.cons_append, parseRep, List.append_assoc]
      rw [hd, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega),
        readInt_intEncode lim .fieldIndex (n := 3) (hi := bit never 0x08) _
        (by decide) (by cases never <;> decide) (by cases never <;> decide) fits.1.1 fits.1.2]
      simp only [readStr8_strEncode lim rest fits.2]
      cases never <;> simp only [bit, Bool.false_eq_true, ↓reduceIte] <;>
        · have c : (0x08 + min i (2 ^ 3 - 1)) / 0x08 % 2 = 1 := by omega
          have d : (0 + min i (2 ^ 3 - 1)) / 0x08 % 2 = 0 := by omega
          simp_all
  | literal never name v =>
    obtain ⟨b0, r, he, hr, hb⟩ := readStr_strEncode lim (strEncode 8 0 h2 v ++ rest)
      (N := 4) (hi := 0x20 + bit never 0x10) (huff := h1) (s := name) (by decide) (by decide)
      (by cases never <;> decide) (by cases never <;> decide) fits.1
    simp only [Rep.encode, List.append_assoc, he, parseRep]
    have hm : (if h1 = true then 2 ^ (4 - 1) else 0) ≤ 8 := by split <;> simp
    have hbit : bit never 0x10 ≤ 0x10 := by cases never <;> decide
    rw [hb, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), hr]
    simp only [readStr8_strEncode lim rest fits.2]
    have hmin : min (strData h1 name).length (2 ^ (4 - 1) - 1) ≤ 7 := by omega
    cases never <;> cases h1 <;> simp only [bit, Bool.false_eq_true, ↓reduceIte] <;>
      · have a : (0x20 + 0x10 + 2 ^ (4 - 1) + min (strData true name).length (2 ^ (4 - 1) - 1)) / 0x10 % 2 = 1 := by omega
        have b : (0x20 + 0 + 2 ^ (4 - 1) + min (strData true name).length (2 ^ (4 - 1) - 1)) / 0x10 % 2 = 0 := by omega
        have c : (0x20 + 0x10 + 0 + min (strData false name).length (2 ^ (4 - 1) - 1)) / 0x10 % 2 = 1 := by omega
        have d : (0x20 + 0 + 0 + min (strData false name).length (2 ^ (4 - 1) - 1)) / 0x10 % 2 = 0 := by omega
        simp_all

/-! ## The encoder's output is a permitted encoding -/

/-- Limits that admit every integer and string length up to `B`. -/
def bigLimits (B : Nat) : Limits where
  maxValue := fun _ => 2 ^ 62 - 1 + B
  maxOctets := fun _ => 9 + B
  maxStringLength := B
  value_floor := fun _ => Nat.le_add_right _ _
  octets_floor := fun _ => Nat.le_add_right _ _

theorem intFits_big {B : Nat} (u : IntUse) (n : Nat) {v : Nat} (hv : v ≤ B) :
    IntFits (bigLimits B) u n v := by
  refine ⟨by simp only [bigLimits]; omega, ?_⟩
  simp only [bigLimits, intTail]
  split
  · simp
  · have := PrefixInt.contEncode_length_le (v - (2 ^ n - 1)); omega

theorem strFits_big {B N : Nat} {huff : Bool} {s : Bytes} (hs : (strData huff s).length ≤ B) :
    StrFits (bigLimits B) N huff s := ⟨hs, intFits_big _ _ hs⟩

/-- Sections 4.1 and 4.3: the shortest encoding is one of the encodings
`EncoderInstrOctets` permits, with either Huffman choice. -/
theorem encoderInstrOctets_encode (i : EncoderInstr) (h1 h2 : Bool) :
    EncoderInstrOctets i (i.encode h1 h2) := by
  cases i with
  | setCapacity c =>
    exact ⟨bigLimits c, by simpa using parseEncoderInstr_encode _ (.setCapacity c) h1 h2 [] (intFits_big _ _ (Nat.le_refl _))⟩
  | duplicate r =>
    exact ⟨bigLimits r, by simpa using parseEncoderInstr_encode _ (.duplicate r) h1 h2 [] (intFits_big _ _ (Nat.le_refl _))⟩
  | insertNameRef ref v =>
    cases ref with
    | static x =>
      refine ⟨bigLimits (x + (strData h1 v).length), by
        simpa using parseEncoderInstr_encode _ (.insertNameRef (.static x) v) h1 h2 []
          ⟨intFits_big _ _ (by omega), strFits_big (by omega)⟩⟩
    | dynamic x =>
      refine ⟨bigLimits (x + (strData h1 v).length), by
        simpa using parseEncoderInstr_encode _ (.insertNameRef (.dynamic x) v) h1 h2 []
          ⟨intFits_big _ _ (by omega), strFits_big (by omega)⟩⟩
  | insertLiteral n v =>
    refine ⟨bigLimits ((strData h1 n).length + (strData h2 v).length), by
      simpa using parseEncoderInstr_encode _ (.insertLiteral n v) h1 h2 []
        ⟨strFits_big (by omega), strFits_big (by omega)⟩⟩

/-- Sections 4.1 and 4.4: the shortest encoding of decoder feedback is
permitted. -/
theorem decoderInstrOctets_encode (i : DecoderInstr) : DecoderInstrOctets i i.encode := by
  cases i with
  | sectionAck s => exact ⟨bigLimits s, by simpa using parseDecoderInstr_encode _ (.sectionAck s) [] (intFits_big _ _ (Nat.le_refl _))⟩
  | streamCancel s => exact ⟨bigLimits s, by simpa using parseDecoderInstr_encode _ (.streamCancel s) [] (intFits_big _ _ (Nat.le_refl _))⟩
  | insertCountIncrement k =>
    exact ⟨bigLimits k, by simpa using parseDecoderInstr_encode _ (.insertCountIncrement k) [] (intFits_big _ _ (Nat.le_refl _))⟩

/-- Sections 4.1 and 4.5: the shortest encoding of a representation is
permitted, with either Huffman choice. -/
theorem repOctets_encode (rep : Rep) (h1 h2 : Bool) : RepOctets rep (rep.encode h1 h2) := by
  cases rep with
  | indexed ref =>
    cases ref with
    | static x => exact ⟨bigLimits x, by simpa using parseRep_encode _ (.indexed (.static x)) h1 h2 [] (intFits_big _ _ (Nat.le_refl _))⟩
    | relative x => exact ⟨bigLimits x, by simpa using parseRep_encode _ (.indexed (.relative x)) h1 h2 [] (intFits_big _ _ (Nat.le_refl _))⟩
    | postBase x => exact ⟨bigLimits x, by simpa using parseRep_encode _ (.indexed (.postBase x)) h1 h2 [] (intFits_big _ _ (Nat.le_refl _))⟩
  | literalRef never ref v =>
    cases ref with
    | static x =>
      exact ⟨bigLimits (x + (strData h1 v).length), by
        simpa using parseRep_encode _ (.literalRef never (.static x) v) h1 h2 []
          ⟨intFits_big _ _ (by omega), strFits_big (by omega)⟩⟩
    | relative x =>
      exact ⟨bigLimits (x + (strData h1 v).length), by
        simpa using parseRep_encode _ (.literalRef never (.relative x) v) h1 h2 []
          ⟨intFits_big _ _ (by omega), strFits_big (by omega)⟩⟩
    | postBase x =>
      exact ⟨bigLimits (x + (strData h1 v).length), by
        simpa using parseRep_encode _ (.literalRef never (.postBase x) v) h1 h2 []
          ⟨intFits_big _ _ (by omega), strFits_big (by omega)⟩⟩
  | literal never name v =>
    exact ⟨bigLimits ((strData h1 name).length + (strData h2 v).length), by
      simpa using parseRep_encode _ (.literal never name v) h1 h2 []
        ⟨strFits_big (by omega), strFits_big (by omega)⟩⟩

/-- Section 4.5.1: the encoder's prefix is a permitted prefix for its
Required Insert Count and Base. -/
theorem prefixOctets_encodePrefix (maxTableCapacity ric base : Nat) :
    PrefixOctets maxTableCapacity ric base (encodePrefix maxTableCapacity ric base) := by
  let enc := encodeRequiredInsertCount maxTableCapacity ric
  let B := enc + base + ric
  have r1 := readInt_intEncode (bigLimits B) .requiredInsertCount (n := 8) (hi := 0) (v := enc)
    (intEncode 7 (if ric ≤ base then 0 else 0x80) (if ric ≤ base then base - ric else ric - base - 1))
    (by decide) (by decide) (by decide) (intFits_big (B := B) _ 8 (by omega)).1
    (intFits_big (B := B) _ 8 (by omega)).2
  by_cases hle : ric ≤ base
  · have hd := intHead_toNat (n := 7) (hi := 0) (v := base - ric) (by decide) (by decide) (by decide)
    have r2 := readInt_intEncode (bigLimits B) .deltaBase (n := 7) (hi := 0) (v := base - ric) []
      (by decide) (by decide) (by decide) (intFits_big (B := B) _ 7 (by omega)).1
      (intFits_big (B := B) _ 7 (by omega)).2
    simp only [hle, ↓reduceIte] at r1
    refine ⟨bigLimits B, intHead 8 0 enc, intTail 8 enc ++ intEncode 7 0 (base - ric), enc,
      intEncode 7 0 (base - ric), intHead 7 0 (base - ric), intTail 7 (base - ric), base - ric,
      ?_, r1, rfl, intEncode_eq _ _ _, by simpa using r2, ?_⟩
    · simp [encodePrefix, hle, intEncode_eq, enc]
    · have sign : ¬ (0 + min (base - ric) (2 ^ 7 - 1) ≥ 0x80) := by omega
      simp only [hd, decodeBase, sign, decide_false, Bool.false_eq_true, ↓reduceIte]
      congr 1; omega
  · have hd := intHead_toNat (n := 7) (hi := 0x80) (v := ric - base - 1) (by decide) (by decide) (by decide)
    have r2 := readInt_intEncode (bigLimits B) .deltaBase (n := 7) (hi := 0x80) (v := ric - base - 1) []
      (by decide) (by decide) (by decide) (intFits_big (B := B) _ 7 (by omega)).1
      (intFits_big (B := B) _ 7 (by omega)).2
    simp only [hle, ↓reduceIte] at r1
    refine ⟨bigLimits B, intHead 8 0 enc, intTail 8 enc ++ intEncode 7 0x80 (ric - base - 1), enc,
      intEncode 7 0x80 (ric - base - 1), intHead 7 0x80 (ric - base - 1), intTail 7 (ric - base - 1),
      ric - base - 1, ?_, r1, rfl, intEncode_eq _ _ _, by simpa using r2, ?_⟩
    · simp [encodePrefix, hle, intEncode_eq, enc]
    · have sign : 0x80 + min (ric - base - 1) (2 ^ 7 - 1) ≥ 0x80 := by omega
      have small : ¬ ric ≤ ric - base - 1 := by omega
      simp only [hd, decodeBase, sign, decide_true, small, ↓reduceIte]
      congr 1; omega

/-! ## One meaning

The limits only decide whether a reader gives up; when two decoders with
different limits both accept the same octets, they read the same value and
leave the same octets. So each `Octets` relation, an existential over limits,
gives every byte string at most one meaning. -/

theorem readIntCont_ok {lim : Limits} {u : IntUse} {acc m count v : Nat} {bs rest : Bytes}
    (h : readIntCont lim u acc m count bs = .ok (v, rest)) :
    ∃ cs, bs = cs ++ rest ∧ PrefixInt.isContList cs = true ∧
      v = acc + PrefixInt.contValue cs * 2 ^ m := by
  unfold readIntCont at h
  split at h
  · rename_i v' rest' hr
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨cs, he, hc, hv, -, -⟩ := PrefixInt.readCont_value _ _ _ _ _ _ _ hr
    exact ⟨cs, he, hc, hv⟩
  · cases h
  · cases h

theorem readInt_det {lim₁ lim₂ : Limits} {u₁ u₂ : IntUse} {n : Nat} {b : UInt8} {bs : Bytes}
    {v₁ v₂ : Nat} {r₁ r₂ : Bytes}
    (h₁ : readInt lim₁ u₁ n b bs = .ok (v₁, r₁)) (h₂ : readInt lim₂ u₂ n b bs = .ok (v₂, r₂)) :
    v₁ = v₂ ∧ r₁ = r₂ := by
  unfold readInt at h₁ h₂
  simp only at h₁ h₂
  split at h₁
  · rw [ite_eq_left (by assumption)] at h₂
    simp only [Except.ok.injEq, Prod.mk.injEq] at h₁ h₂
    exact ⟨h₁.1.symm.trans h₂.1, h₁.2.symm.trans h₂.2⟩
  · rw [ite_eq_right (by assumption)] at h₂
    obtain ⟨c₁, e₁, k₁, w₁⟩ := readIntCont_ok h₁
    obtain ⟨c₂, e₂, k₂, w₂⟩ := readIntCont_ok h₂
    have same := PrefixInt.isContList_prefix_unique c₁ c₂ r₁ r₂ k₁ k₂ (e₁.symm.trans e₂)
    subst same
    exact ⟨w₁.trans w₂.symm, List.append_cancel_left (e₁.symm.trans e₂)⟩

theorem readStr_det {lim₁ lim₂ : Limits} {N : Nat} {b : UInt8} {bs : Bytes} {x y : Bytes × Bytes}
    (h₁ : readStr lim₁ N b bs = .ok x) (h₂ : readStr lim₂ N b bs = .ok y) : x = y := by
  unfold readStr at h₁ h₂
  simp only at h₁ h₂
  rcases a₁ : readInt lim₁ .stringLength (N - 1) b bs with _ | ⟨l₁, s₁⟩ <;> rw [a₁] at h₁
  · cases h₁
  rcases a₂ : readInt lim₂ .stringLength (N - 1) b bs with _ | ⟨l₂, s₂⟩ <;> rw [a₂] at h₂
  · cases h₂
  obtain ⟨rfl, rfl⟩ := readInt_det a₁ a₂
  simp only at h₁ h₂
  split at h₁
  · cases h₁
  split at h₂
  · cases h₂
  split at h₁
  · cases h₁
  rw [ite_eq_right (by assumption)] at h₂
  split at h₁ <;> rename_i hh
  · rw [ite_eq_left hh] at h₂
    split at h₁
    · rename_i d₁ hd₁
      rw [hd₁] at h₂
      simp only [Except.ok.injEq] at h₁ h₂
      exact h₁.symm.trans h₂
    · cases h₁
  · rw [ite_eq_right hh] at h₂
    simp only [Except.ok.injEq] at h₁ h₂
    exact h₁.symm.trans h₂

theorem readStr8_det {lim₁ lim₂ : Limits} {bs : Bytes} {x y : Bytes × Bytes}
    (h₁ : readStr8 lim₁ bs = .ok x) (h₂ : readStr8 lim₂ bs = .ok y) : x = y := by
  cases bs with
  | nil => cases h₁
  | cons b bs => exact readStr_det h₁ h₂

/-- Section 4.3: a byte string is the encoding of at most one encoder
instruction, whatever limits accept it. -/
theorem parseEncoderInstr_det {lim₁ lim₂ : Limits} {bs : Bytes} {x y : EncoderInstr × Bytes}
    (h₁ : parseEncoderInstr lim₁ bs = .ok x) (h₂ : parseEncoderInstr lim₂ bs = .ok y) : x = y := by
  cases bs with
  | nil => cases h₁
  | cons b bs =>
    simp only [parseEncoderInstr] at h₁ h₂
    split at h₁ <;> rename_i c₁
    · rw [ite_eq_left c₁] at h₂
      rcases a₁ : readInt lim₁ .nameIndex 6 b bs with _ | ⟨i₁, s₁⟩ <;> rw [a₁] at h₁
      · cases h₁
      rcases a₂ : readInt lim₂ .nameIndex 6 b bs with _ | ⟨i₂, s₂⟩ <;> rw [a₂] at h₂
      · cases h₂
      obtain ⟨rfl, rfl⟩ := readInt_det a₁ a₂
      simp only at h₁ h₂
      rcases t₁ : readStr8 lim₁ s₁ with _ | ⟨v₁, q₁⟩ <;> rw [t₁] at h₁
      · cases h₁
      rcases t₂ : readStr8 lim₂ s₁ with _ | ⟨v₂, q₂⟩ <;> rw [t₂] at h₂
      · cases h₂
      cases readStr8_det t₁ t₂
      simp only [Except.ok.injEq] at h₁ h₂
      exact h₁.symm.trans h₂
    rw [ite_eq_right c₁] at h₂
    split at h₁ <;> rename_i c₂
    · rw [ite_eq_left c₂] at h₂
      rcases a₁ : readStr lim₁ 6 b bs with _ | ⟨n₁, s₁⟩ <;> rw [a₁] at h₁
      · cases h₁
      rcases a₂ : readStr lim₂ 6 b bs with _ | ⟨n₂, s₂⟩ <;> rw [a₂] at h₂
      · cases h₂
      cases readStr_det a₁ a₂
      simp only at h₁ h₂
      rcases t₁ : readStr8 lim₁ s₁ with _ | ⟨v₁, q₁⟩ <;> rw [t₁] at h₁
      · cases h₁
      rcases t₂ : readStr8 lim₂ s₁ with _ | ⟨v₂, q₂⟩ <;> rw [t₂] at h₂
      · cases h₂
      cases readStr8_det t₁ t₂
      simp only [Except.ok.injEq] at h₁ h₂
      exact h₁.symm.trans h₂
    rw [ite_eq_right c₂] at h₂
    split at h₁ <;> rename_i c₃
    · rw [ite_eq_left c₃] at h₂
      rcases a₁ : readInt lim₁ .capacity 5 b bs with _ | ⟨i₁, s₁⟩ <;> rw [a₁] at h₁
      · cases h₁
      rcases a₂ : readInt lim₂ .capacity 5 b bs with _ | ⟨i₂, s₂⟩ <;> rw [a₂] at h₂
      · cases h₂
      obtain ⟨rfl, rfl⟩ := readInt_det a₁ a₂
      simp only [Except.ok.injEq] at h₁ h₂
      exact h₁.symm.trans h₂
    · rw [ite_eq_right c₃] at h₂
      rcases a₁ : readInt lim₁ .duplicateIndex 5 b bs with _ | ⟨i₁, s₁⟩ <;> rw [a₁] at h₁
      · cases h₁
      rcases a₂ : readInt lim₂ .duplicateIndex 5 b bs with _ | ⟨i₂, s₂⟩ <;> rw [a₂] at h₂
      · cases h₂
      obtain ⟨rfl, rfl⟩ := readInt_det a₁ a₂
      simp only [Except.ok.injEq] at h₁ h₂
      exact h₁.symm.trans h₂

theorem encoderInstrOctets_unique {i j : EncoderInstr} {bytes : Bytes}
    (hi : EncoderInstrOctets i bytes) (hj : EncoderInstrOctets j bytes) : i = j := by
  obtain ⟨l₁, h₁⟩ := hi
  obtain ⟨l₂, h₂⟩ := hj
  have := parseEncoderInstr_det h₁ h₂
  simp only [Prod.mk.injEq] at this
  exact this.1

/-- Section 4.4: a byte string is the encoding of at most one decoder
instruction. -/
theorem parseDecoderInstr_det {lim₁ lim₂ : Limits} {bs : Bytes} {x y : DecoderInstr × Bytes}
    (h₁ : parseDecoderInstr lim₁ bs = .ok x) (h₂ : parseDecoderInstr lim₂ bs = .ok y) : x = y := by
  cases bs with
  | nil => cases h₁
  | cons b bs =>
    simp only [parseDecoderInstr] at h₁ h₂
    split at h₁ <;> rename_i c₁
    · rw [ite_eq_left c₁] at h₂
      rcases a₁ : readInt lim₁ .streamId 7 b bs with _ | ⟨i₁, s₁⟩ <;> rw [a₁] at h₁
      · cases h₁
      rcases a₂ : readInt lim₂ .streamId 7 b bs with _ | ⟨i₂, s₂⟩ <;> rw [a₂] at h₂
      · cases h₂
      obtain ⟨rfl, rfl⟩ := readInt_det a₁ a₂
      simp only [Except.ok.injEq] at h₁ h₂
      exact h₁.symm.trans h₂
    rw [ite_eq_right c₁] at h₂
    split at h₁ <;> rename_i c₂
    · rw [ite_eq_left c₂] at h₂
      rcases a₁ : readInt lim₁ .streamId 6 b bs with _ | ⟨i₁, s₁⟩ <;> rw [a₁] at h₁
      · cases h₁
      rcases a₂ : readInt lim₂ .streamId 6 b bs with _ | ⟨i₂, s₂⟩ <;> rw [a₂] at h₂
      · cases h₂
      obtain ⟨rfl, rfl⟩ := readInt_det a₁ a₂
      simp only [Except.ok.injEq] at h₁ h₂
      exact h₁.symm.trans h₂
    · rw [ite_eq_right c₂] at h₂
      rcases a₁ : readInt lim₁ .increment 6 b bs with _ | ⟨i₁, s₁⟩ <;> rw [a₁] at h₁
      · cases h₁
      rcases a₂ : readInt lim₂ .increment 6 b bs with _ | ⟨i₂, s₂⟩ <;> rw [a₂] at h₂
      · cases h₂
      obtain ⟨rfl, rfl⟩ := readInt_det a₁ a₂
      simp only [Except.ok.injEq] at h₁ h₂
      exact h₁.symm.trans h₂

theorem decoderInstrOctets_unique {i j : DecoderInstr} {bytes : Bytes}
    (hi : DecoderInstrOctets i bytes) (hj : DecoderInstrOctets j bytes) : i = j := by
  obtain ⟨l₁, h₁⟩ := hi
  obtain ⟨l₂, h₂⟩ := hj
  have := parseDecoderInstr_det h₁ h₂
  simp only [Prod.mk.injEq] at this
  exact this.1

/-- Section 4.5: a byte string is the encoding of at most one representation. -/
theorem parseRep_det {lim₁ lim₂ : Limits} {bs : Bytes} {x y : Rep × Bytes}
    (h₁ : parseRep lim₁ bs = .ok x) (h₂ : parseRep lim₂ bs = .ok y) : x = y := by
  cases bs with
  | nil => cases h₁
  | cons b bs =>
    simp only [parseRep] at h₁ h₂
    split at h₁ <;> rename_i c₁
    · rw [ite_eq_left c₁] at h₂
      rcases a₁ : readInt lim₁ .fieldIndex 6 b bs with _ | ⟨i₁, s₁⟩ <;> rw [a₁] at h₁
      · cases h₁
      rcases a₂ : readInt lim₂ .fieldIndex 6 b bs with _ | ⟨i₂, s₂⟩ <;> rw [a₂] at h₂
      · cases h₂
      obtain ⟨rfl, rfl⟩ := readInt_det a₁ a₂
      simp only at h₁ h₂
      simp only [Except.ok.injEq] at h₁ h₂
      exact h₁.symm.trans h₂
    rw [ite_eq_right c₁] at h₂
    split at h₁ <;> rename_i c₂
    · rw [ite_eq_left c₂] at h₂
      rcases a₁ : readInt lim₁ .fieldIndex 4 b bs with _ | ⟨i₁, s₁⟩ <;> rw [a₁] at h₁
      · cases h₁
      rcases a₂ : readInt lim₂ .fieldIndex 4 b bs with _ | ⟨i₂, s₂⟩ <;> rw [a₂] at h₂
      · cases h₂
      obtain ⟨rfl, rfl⟩ := readInt_det a₁ a₂
      simp only at h₁ h₂
      rcases t₁ : readStr8 lim₁ s₁ with _ | ⟨v₁, q₁⟩ <;> rw [t₁] at h₁
      · cases h₁
      rcases t₂ : readStr8 lim₂ s₁ with _ | ⟨v₂, q₂⟩ <;> rw [t₂] at h₂
      · cases h₂
      cases readStr8_det t₁ t₂
      simp only [Except.ok.injEq] at h₁ h₂
      exact h₁.symm.trans h₂
    rw [ite_eq_right c₂] at h₂
    split at h₁ <;> rename_i c₃
    · rw [ite_eq_left c₃] at h₂
      rcases a₁ : readStr lim₁ 4 b bs with _ | ⟨n₁, s₁⟩ <;> rw [a₁] at h₁
      · cases h₁
      rcases a₂ : readStr lim₂ 4 b bs with _ | ⟨n₂, s₂⟩ <;> rw [a₂] at h₂
      · cases h₂
      cases readStr_det a₁ a₂
      simp only at h₁ h₂
      rcases t₁ : readStr8 lim₁ s₁ with _ | ⟨v₁, q₁⟩ <;> rw [t₁] at h₁
      · cases h₁
      rcases t₂ : readStr8 lim₂ s₁ with _ | ⟨v₂, q₂⟩ <;> rw [t₂] at h₂
      · cases h₂
      cases readStr8_det t₁ t₂
      simp only [Except.ok.injEq] at h₁ h₂
      exact h₁.symm.trans h₂
    rw [ite_eq_right c₃] at h₂
    split at h₁ <;> rename_i c₄
    · rw [ite_eq_left c₄] at h₂
      rcases a₁ : readInt lim₁ .fieldIndex 4 b bs with _ | ⟨i₁, s₁⟩ <;> rw [a₁] at h₁
      · cases h₁
      rcases a₂ : readInt lim₂ .fieldIndex 4 b bs with _ | ⟨i₂, s₂⟩ <;> rw [a₂] at h₂
      · cases h₂
      obtain ⟨rfl, rfl⟩ := readInt_det a₁ a₂
      simp only at h₁ h₂
      simp only [Except.ok.injEq] at h₁ h₂
      exact h₁.symm.trans h₂
    · rw [ite_eq_right c₄] at h₂
      rcases a₁ : readInt lim₁ .fieldIndex 3 b bs with _ | ⟨i₁, s₁⟩ <;> rw [a₁] at h₁
      · cases h₁
      rcases a₂ : readInt lim₂ .fieldIndex 3 b bs with _ | ⟨i₂, s₂⟩ <;> rw [a₂] at h₂
      · cases h₂
      obtain ⟨rfl, rfl⟩ := readInt_det a₁ a₂
      simp only at h₁ h₂
      rcases t₁ : readStr8 lim₁ s₁ with _ | ⟨v₁, q₁⟩ <;> rw [t₁] at h₁
      · cases h₁
      rcases t₂ : readStr8 lim₂ s₁ with _ | ⟨v₂, q₂⟩ <;> rw [t₂] at h₂
      · cases h₂
      cases readStr8_det t₁ t₂
      simp only [Except.ok.injEq] at h₁ h₂
      exact h₁.symm.trans h₂

theorem repOctets_unique {r q : Rep} {bytes : Bytes}
    (hr : RepOctets r bytes) (hq : RepOctets q bytes) : r = q := by
  obtain ⟨l₁, h₁⟩ := hr
  obtain ⟨l₂, h₂⟩ := hq
  have := parseRep_det h₁ h₂
  simp only [Prod.mk.injEq] at this
  exact this.1

/-! ## Acceptance, against the shared specs' grammars

QPACK's integers are RFC 7541 Section 5.1 integers (Section 4.1.1) and its
string literals RFC 7541 Section 5.2 strings with an N-bit prefix
(Section 4.1.2). The prefix-int spec states which octet strings represent an
integer (`PrefixInt.Represents`), and the Huffman spec which octets decode to
a string (`HuffmanDecodesTo`). The QPACK readers accept exactly those, within
the decoder's limits ("Integer encodings that exceed implementation limits --
in value or octet length -- MUST be treated as decoding errors"). -/

/-- Section 4.1.1: `readInt` accepts exactly one RFC 7541 integer
representation within the limits; the octet count includes the prefix
octet, as `Limits.forUse` says. -/
theorem readInt_iff (lim : Limits) (u : IntUse) (N : PrefixInt.PrefixSize) (b : UInt8)
    (rest r : Bytes) (v : Nat) :
    readInt lim u N.n b rest = .ok (v, r) ↔
      ∃ rep, b :: rest = rep ++ r ∧ PrefixInt.Represents N rep v ∧
        v ≤ lim.maxValue u ∧ rep.length ≤ lim.maxOctets u + 1 := by
  have floor := lim.value_floor u
  have small : 2 ^ N.n ≤ 256 := by
    have := N.le_eight
    calc 2 ^ N.n ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) this
      _ = 256 := rfl
  constructor
  · intro h
    unfold readInt at h
    simp only at h
    split at h
    · rename_i hp
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨[b], rfl, ?_, by omega, by simp⟩
      exact PrefixInt.Represents.inPrefix b hp
    · rename_i hp
      unfold readIntCont at h
      split at h
      · rename_i v' r' hr
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨cs, rfl, hc, hv, ho, hm⟩ := PrefixInt.readCont_value _ _ _ _ _ _ _ hr
        refine ⟨b :: cs, rfl, ?_, hm, ?_⟩
        · have hmax : PrefixInt.prefixBits N b = N.maxPrefix := by
            have := PrefixInt.prefixBits_le N b
            unfold PrefixInt.prefixBits PrefixInt.PrefixSize.maxPrefix at *
            omega
          have e := PrefixInt.Represents.extended b cs hmax hc
          rwa [show N.maxPrefix + PrefixInt.contValue cs = v' by
            rw [hv]; simp [PrefixInt.PrefixSize.maxPrefix]] at e
        · simp only [Limits.forUse] at ho; simp only [List.length_cons]; omega
      · cases h
      · cases h
  · rintro ⟨rep, he, hr, hv, ho⟩
    cases hr with
    | inPrefix b' hp =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      unfold readInt
      simp only [PrefixInt.prefixBits, PrefixInt.PrefixSize.maxPrefix] at hp ⊢
      rw [ite_eq_left hp]
    | extended b' cs hp hc =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      unfold readInt
      simp only [PrefixInt.prefixBits, PrefixInt.PrefixSize.maxPrefix] at hp ⊢
      rw [ite_eq_right (by omega)]
      unfold readIntCont
      simp only [List.length_cons] at ho
      rw [PrefixInt.readCont_complete _ _ _ _ _ _ hc (by simp only [Limits.forUse]; omega)
        (by simp only [Limits.forUse, PrefixInt.PrefixSize.maxPrefix, Nat.pow_zero, Nat.mul_one] at hv ⊢; omega)]
      simp

/-- Section 4.1.2: `readStr` accepts exactly an RFC 7541 string literal with
an `N`-bit prefix: the H bit, a length that is an integer representation with
an `N-1`-bit prefix, then that many octets, which are the string itself or,
with H set, octets the Huffman spec decodes to it. -/
theorem readStr_iff (lim : Limits) (N : Nat) (M : PrefixInt.PrefixSize) (hM : M.n = N - 1)
    (b : UInt8) (rest : Bytes) (s r : Bytes) :
    readStr lim N b rest = .ok (s, r) ↔
      ∃ rep data, b :: rest = rep ++ data ++ r ∧ PrefixInt.Represents M rep data.length ∧
        data.length ≤ lim.maxValue .stringLength ∧ rep.length ≤ lim.maxOctets .stringLength + 1 ∧
        data.length ≤ lim.maxStringLength ∧
        (if (b.toNat / 2 ^ (N - 1)) % 2 == 1 then Fictionet.Spec.Huffman.HuffmanDecodesTo data s
          else data = s) := by
  constructor
  · intro h
    unfold readStr at h
    simp only at h
    rcases a : readInt lim .stringLength (N - 1) b rest with _ | ⟨len, rest'⟩ <;> rw [a] at h
    · cases h
    rw [← hM, readInt_iff] at a
    obtain ⟨rep, he, hr, hv, ho⟩ := a
    simp only at h
    split at h
    · cases h
    rename_i hlen
    split at h
    · cases h
    rename_i hlong
    have tl : (rest'.take len).length = len := List.length_take_of_le (by omega)
    have key : (if (b.toNat / 2 ^ (N - 1)) % 2 == 1 then
        Fictionet.Spec.Huffman.HuffmanDecodesTo (rest'.take len) s else rest'.take len = s) ∧
        r = rest'.drop len := by
      split at h <;> rename_i hh
      · split at h
        · rename_i d hd
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [hh, ↓reduceIte]
          exact ⟨(huffmanDecode_iff _ _).mp hd, trivial⟩
        · cases h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [hh]
    refine ⟨rep, rest'.take len, ?_, by rw [tl]; exact hr, by rw [tl]; exact hv, ho,
      by rw [tl]; omega, key.1⟩
    rw [he, key.2, List.append_assoc, List.take_append_drop]
  · rintro ⟨rep, data, he, hr, hv, ho, hlen, hdata⟩
    have a : readInt lim .stringLength (N - 1) b rest = .ok (data.length, data ++ r) := by
      rw [← hM, readInt_iff]
      exact ⟨rep, by rw [he, List.append_assoc], hr, hv, ho⟩
    unfold readStr
    simp only
    rw [a]
    simp only
    rw [ite_eq_right (by omega), ite_eq_right (by simp), List.take_left' rfl, List.drop_left' rfl]
    split <;> rename_i hh
    · simp only [hh, ↓reduceIte] at hdata
      rw [(huffmanDecode_iff _ _).mpr hdata]
    · simp only [hh, Bool.false_eq_true, ↓reduceIte] at hdata
      simp [hdata]

/-! ## Acceptance of decoder instructions (Section 4.4)

The layouts of Figures 8 to 10: the pattern bits of the first octet, then an
RFC 7541 integer with a 7- or 6-bit prefix. The reader accepts exactly these,
within its limits. -/

def P7 : PrefixInt.PrefixSize := ⟨7, by decide, by decide⟩
def P6 : PrefixInt.PrefixSize := ⟨6, by decide, by decide⟩

/-- An integer of use `u` with prefix `N` that a decoder with limits `lim`
accepts: an RFC 7541 representation within the limits. -/
def IntRep (lim : Limits) (u : IntUse) (N : PrefixInt.PrefixSize) (rep : Bytes) (v : Nat) : Prop :=
  PrefixInt.Represents N rep v ∧ v ≤ lim.maxValue u ∧ rep.length ≤ lim.maxOctets u + 1

/-- Figures 8 to 10: the octets of a decoder instruction. -/
def DecoderInstrLayout (lim : Limits) : DecoderInstr → Bytes → Prop
  | .sectionAck s, bs => ∃ b r, bs = b :: r ∧ 0x80 ≤ b.toNat ∧ IntRep lim .streamId P7 bs s
  | .streamCancel s, bs => ∃ b r, bs = b :: r ∧ 0x40 ≤ b.toNat ∧ b.toNat < 0x80 ∧ IntRep lim .streamId P6 bs s
  | .insertCountIncrement k, bs => ∃ b r, bs = b :: r ∧ b.toNat < 0x40 ∧ IntRep lim .increment P6 bs k

theorem parseDecoderInstr_iff (lim : Limits) (bs rest : Bytes) (i : DecoderInstr) :
    parseDecoderInstr lim bs = .ok (i, rest) ↔
      ∃ consumed, bs = consumed ++ rest ∧ DecoderInstrLayout lim i consumed := by
  constructor
  · intro h
    cases bs with
    | nil => cases h
    | cons b bs =>
      simp only [parseDecoderInstr] at h
      split at h <;> rename_i c1
      · rcases a : readInt lim .streamId 7 b bs with _ | ⟨s, r⟩ <;> rw [a] at h
        · cases h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨rep, he, hr, hv, ho⟩ := (readInt_iff lim .streamId P7 b bs _ s).mp a
        cases rep with
        | nil => cases hr
        | cons b' r' =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨b :: r', rfl, b, r', rfl, c1, hr, hv, ho⟩
      split at h <;> rename_i c2
      · rcases a : readInt lim .streamId 6 b bs with _ | ⟨s, r⟩ <;> rw [a] at h
        · cases h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨rep, he, hr, hv, ho⟩ := (readInt_iff lim .streamId P6 b bs _ s).mp a
        cases rep with
        | nil => cases hr
        | cons b' r' =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨b :: r', rfl, b, r', rfl, c2, by omega, hr, hv, ho⟩
      · rcases a : readInt lim .increment 6 b bs with _ | ⟨k, r⟩ <;> rw [a] at h
        · cases h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨rep, he, hr, hv, ho⟩ := (readInt_iff lim .increment P6 b bs _ k).mp a
        cases rep with
        | nil => cases hr
        | cons b' r' =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨b :: r', rfl, b, r', rfl, by omega, hr, hv, ho⟩
  · rintro ⟨consumed, rfl, layout⟩
    cases i with
    | sectionAck s =>
      obtain ⟨b, r, rfl, c, hr, hv, ho⟩ := layout
      have a := (readInt_iff lim .streamId P7 b (r ++ rest) rest s).mpr ⟨b :: r, rfl, hr, hv, ho⟩
      simp only [List.cons_append, parseDecoderInstr]
      rw [ite_eq_left c]
      exact (show readInt lim .streamId 7 b (r ++ rest) = .ok (s, rest) from a) ▸ rfl
    | streamCancel s =>
      obtain ⟨b, r, rfl, c1, c2, hr, hv, ho⟩ := layout
      have a := (readInt_iff lim .streamId P6 b (r ++ rest) rest s).mpr ⟨b :: r, rfl, hr, hv, ho⟩
      simp only [List.cons_append, parseDecoderInstr]
      rw [ite_eq_right (by omega), ite_eq_left c1]
      exact (show readInt lim .streamId 6 b (r ++ rest) = .ok (s, rest) from a) ▸ rfl
    | insertCountIncrement k =>
      obtain ⟨b, r, rfl, c, hr, hv, ho⟩ := layout
      have a := (readInt_iff lim .increment P6 b (r ++ rest) rest k).mpr ⟨b :: r, rfl, hr, hv, ho⟩
      simp only [List.cons_append, parseDecoderInstr]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact (show readInt lim .increment 6 b (r ++ rest) = .ok (k, rest) from a) ▸ rfl

/-! ## Acceptance of encoder instructions (Section 4.3)

The layouts of Figures 6 to 9 of Section 4.3: the pattern bits of the first
octet, an RFC 7541 integer or an N-bit prefix string literal (Section 4.1.2),
and for the inserts an 8-bit prefix string literal for the value. -/

def P5 : PrefixInt.PrefixSize := ⟨5, by decide, by decide⟩

/-- Section 4.1.2: an `N`-bit prefix string literal whose length has prefix
size `M` (`N - 1`): the length's integer representation (whose first octet
also carries the H bit), then that many octets, the string or, with H set, its
Huffman encoding (RFC 7541 Section 5.2), within the limits. -/
def StrLayout (lim : Limits) (N : Nat) (M : PrefixInt.PrefixSize) (bs s : Bytes) : Prop :=
  ∃ b rep data, bs = rep ++ data ∧ rep.head? = some b ∧ PrefixInt.Represents M rep data.length ∧
    data.length ≤ lim.maxValue .stringLength ∧ rep.length ≤ lim.maxOctets .stringLength + 1 ∧
    data.length ≤ lim.maxStringLength ∧
    (if (b.toNat / 2 ^ (N - 1)) % 2 == 1 then Fictionet.Spec.Huffman.HuffmanDecodesTo data s else data = s)

theorem represents_ne_nil {M : PrefixInt.PrefixSize} {rep : Bytes} {v : Nat}
    (h : PrefixInt.Represents M rep v) : rep ≠ [] := by
  cases h <;> simp

theorem readStr_layout (lim : Limits) (N : Nat) (M : PrefixInt.PrefixSize) (hM : M.n = N - 1)
    (b : UInt8) (bs rest s : Bytes) :
    readStr lim N b bs = .ok (s, rest) ↔
      ∃ consumed, b :: bs = consumed ++ rest ∧ StrLayout lim N M consumed s := by
  rw [readStr_iff lim N M hM b bs s rest]
  constructor
  · rintro ⟨rep, data, he, hr, h1, h2, h3, h4⟩
    obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil (represents_ne_nil hr)
    have hb : c = b := by simp only [List.cons_append, List.cons.injEq] at he; exact he.1.symm
    subst hb
    exact ⟨c :: cs ++ data, by rw [he, List.append_assoc], c, c :: cs, data, rfl, rfl, hr, h1, h2, h3, h4⟩
  · rintro ⟨consumed, he, c, rep, data, rfl, hh, hr, h1, h2, h3, h4⟩
    obtain ⟨c', cs, rfl⟩ := List.exists_cons_of_ne_nil (represents_ne_nil hr)
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    have hb : c' = b := by simp only [List.cons_append, List.cons.injEq] at he; exact he.1.symm
    subst hb
    exact ⟨c' :: cs, data, by rw [he, List.append_assoc], hr, h1, h2, h3, h4⟩

theorem readStr8_layout (lim : Limits) (bs rest s : Bytes) :
    readStr8 lim bs = .ok (s, rest) ↔ ∃ consumed, bs = consumed ++ rest ∧ StrLayout lim 8 P7 consumed s := by
  cases bs with
  | nil =>
    simp only [readStr8, reduceCtorEq, false_iff, not_exists, not_and]
    rintro consumed he ⟨b, rep, data, rfl, -, hr, -⟩
    have := represents_ne_nil hr
    simp only [List.nil_eq, List.append_eq_nil_iff] at he
    exact this he.1.1
  | cons b bs => exact readStr_layout lim 8 P7 rfl b bs rest s

/-- Figures 6 to 9: the octets of an encoder instruction. -/
def EncoderInstrLayout (lim : Limits) : EncoderInstr → Bytes → Prop
  | .insertNameRef ref v, bs => ∃ b r1 r2, bs = r1 ++ r2 ∧ r1.head? = some b ∧ 0x80 ≤ b.toNat ∧
      (match ref with
       | .static i => 0xC0 ≤ b.toNat ∧ IntRep lim .nameIndex P6 r1 i
       | .dynamic i => b.toNat < 0xC0 ∧ IntRep lim .nameIndex P6 r1 i) ∧
      StrLayout lim 8 P7 r2 v
  | .insertLiteral n v, bs => ∃ b r1 r2, bs = r1 ++ r2 ∧ r1.head? = some b ∧ 0x40 ≤ b.toNat ∧
      b.toNat < 0x80 ∧ StrLayout lim 6 P5 r1 n ∧ StrLayout lim 8 P7 r2 v
  | .setCapacity c, bs => ∃ b r, bs = b :: r ∧ 0x20 ≤ b.toNat ∧ b.toNat < 0x40 ∧ IntRep lim .capacity P5 bs c
  | .duplicate i, bs => ∃ b r, bs = b :: r ∧ b.toNat < 0x20 ∧ IntRep lim .duplicateIndex P5 bs i

theorem readInt_layout (lim : Limits) (u : IntUse) (N : PrefixInt.PrefixSize) (b : UInt8) (bs rest : Bytes)
    (v : Nat) : readInt lim u N.n b bs = .ok (v, rest) ↔
      ∃ consumed, b :: bs = consumed ++ rest ∧ consumed.head? = some b ∧ IntRep lim u N consumed v := by
  rw [readInt_iff]
  constructor
  · rintro ⟨rep, he, hr, hv, ho⟩
    obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil (represents_ne_nil hr)
    have hb : c = b := by simp only [List.cons_append, List.cons.injEq] at he; exact he.1.symm
    subst hb
    exact ⟨c :: cs, he, rfl, hr, hv, ho⟩
  · rintro ⟨consumed, he, -, hr, hv, ho⟩
    exact ⟨consumed, he, hr, hv, ho⟩

theorem parseEncoderInstr_iff (lim : Limits) (bs rest : Bytes) (i : EncoderInstr) :
    parseEncoderInstr lim bs = .ok (i, rest) ↔
      ∃ consumed, bs = consumed ++ rest ∧ EncoderInstrLayout lim i consumed := by
  constructor
  · intro h
    cases bs with
    | nil => cases h
    | cons b bs =>
      simp only [parseEncoderInstr] at h
      split at h <;> rename_i c1
      · rcases a : readInt lim .nameIndex 6 b bs with _ | ⟨x, r⟩ <;> rw [a] at h
        · cases h
        simp only at h
        rcases t : readStr8 lim r with _ | ⟨v, r'⟩ <;> rw [t] at h
        · cases h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨c1', he1, hh1, ir⟩ := (readInt_layout lim .nameIndex P6 b bs r x).mp a
        obtain ⟨c2', he2, sl⟩ := (readStr8_layout lim r r' v).mp t
        have bound := UInt8.toNat_lt b
        refine ⟨c1' ++ c2', by rw [he1, he2, List.append_assoc], b, c1', c2', rfl, hh1, c1, ?_, sl⟩
        by_cases e : (b.toNat / 0x40 % 2 == 1) = true
        · simp only [e, ↓reduceIte]
          exact ⟨by simp at e; omega, ir⟩
        · simp only [e, Bool.false_eq_true, ↓reduceIte]
          exact ⟨by simp at e; omega, ir⟩
      split at h <;> rename_i c2
      · rcases a : readStr lim 6 b bs with _ | ⟨n, r⟩ <;> rw [a] at h
        · cases h
        simp only at h
        rcases t : readStr8 lim r with _ | ⟨v, r'⟩ <;> rw [t] at h
        · cases h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨c1', he1, sl1⟩ := (readStr_layout lim 6 P5 rfl b bs r n).mp a
        obtain ⟨c2', he2, sl2⟩ := (readStr8_layout lim r r' v).mp t
        have hh : c1'.head? = some b := by
          obtain ⟨_, rep, _, rfl, -, hr, -⟩ := sl1
          obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil (represents_ne_nil hr)
          simp only [List.cons_append, List.cons.injEq] at he1
          simp [he1.1]
        exact ⟨c1' ++ c2', by rw [he1, he2, List.append_assoc], b, c1', c2', rfl, hh, c2, by omega, sl1, sl2⟩
      split at h <;> rename_i c3
      · rcases a : readInt lim .capacity 5 b bs with _ | ⟨x, r⟩ <;> rw [a] at h
        · cases h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨c', he, hh, ir⟩ := (readInt_layout lim .capacity P5 b bs r x).mp a
        obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_ne_nil (represents_ne_nil ir.1)
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        exact ⟨d :: ds, he, d, ds, rfl, c3, by omega, ir⟩
      · rcases a : readInt lim .duplicateIndex 5 b bs with _ | ⟨x, r⟩ <;> rw [a] at h
        · cases h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨c', he, hh, ir⟩ := (readInt_layout lim .duplicateIndex P5 b bs r x).mp a
        obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_ne_nil (represents_ne_nil ir.1)
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        exact ⟨d :: ds, he, d, ds, rfl, by omega, ir⟩
  · rintro ⟨consumed, rfl, layout⟩
    cases i with
    | insertNameRef ref v =>
      obtain ⟨b, r1, r2, rfl, hh, c1, refRule, sl⟩ := layout
      obtain ⟨d, ds, rfl⟩ : ∃ d ds, r1 = d :: ds := by
        cases r1 with
        | nil => cases hh
        | cons d ds => exact ⟨d, ds, rfl⟩
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      have str := (readStr8_layout lim (r2 ++ rest) rest v).mpr ⟨r2, rfl, sl⟩
      simp only [List.cons_append, List.append_assoc, parseEncoderInstr]
      rw [ite_eq_left c1]
      cases ref with
      | static x =>
        obtain ⟨c2, ir⟩ := refRule
        have a := (readInt_layout lim .nameIndex P6 d (ds ++ (r2 ++ rest)) (r2 ++ rest) x).mpr
          ⟨d :: ds, rfl, rfl, ir⟩
        rw [show readInt lim .nameIndex 6 d (ds ++ (r2 ++ rest)) = .ok (x, r2 ++ rest) from a]
        simp only [str]
        have := UInt8.toNat_lt d
        have : d.toNat / 0x40 % 2 = 1 := by omega
        simp [this]
      | dynamic x =>
        obtain ⟨c2, ir⟩ := refRule
        have a := (readInt_layout lim .nameIndex P6 d (ds ++ (r2 ++ rest)) (r2 ++ rest) x).mpr
          ⟨d :: ds, rfl, rfl, ir⟩
        rw [show readInt lim .nameIndex 6 d (ds ++ (r2 ++ rest)) = .ok (x, r2 ++ rest) from a]
        simp only [str]
        have : d.toNat / 0x40 % 2 = 0 := by omega
        simp [this]
    | insertLiteral n v =>
      obtain ⟨b, r1, r2, rfl, hh, c1, c2, sl1, sl2⟩ := layout
      obtain ⟨d, ds, rfl⟩ : ∃ d ds, r1 = d :: ds := by
        cases r1 with
        | nil => cases hh
        | cons d ds => exact ⟨d, ds, rfl⟩
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      have a := (readStr_layout lim 6 P5 rfl d (ds ++ (r2 ++ rest)) (r2 ++ rest) n).mpr ⟨d :: ds, rfl, sl1⟩
      have str := (readStr8_layout lim (r2 ++ rest) rest v).mpr ⟨r2, rfl, sl2⟩
      simp only [List.cons_append, List.append_assoc, parseEncoderInstr]
      rw [ite_eq_right (by omega), ite_eq_left c1, a]
      simp only [str]
    | setCapacity x =>
      obtain ⟨b, r, rfl, c1, c2, ir⟩ := layout
      have a := (readInt_layout lim .capacity P5 b (r ++ rest) rest x).mpr ⟨b :: r, rfl, rfl, ir⟩
      simp only [List.cons_append, parseEncoderInstr]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left c1]
      rw [show readInt lim .capacity 5 b (r ++ rest) = .ok (x, rest) from a]
    | duplicate x =>
      obtain ⟨b, r, rfl, c1, ir⟩ := layout
      have a := (readInt_layout lim .duplicateIndex P5 b (r ++ rest) rest x).mpr ⟨b :: r, rfl, rfl, ir⟩
      simp only [List.cons_append, parseEncoderInstr]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [show readInt lim .duplicateIndex 5 b (r ++ rest) = .ok (x, rest) from a]

/-! ## Acceptance of field line representations (Section 4.5)

The layouts of Figures 13 to 17: the pattern bits, the T and N bits, an RFC
7541 integer, and string literals. -/

def P4 : PrefixInt.PrefixSize := ⟨4, by decide, by decide⟩
def P3 : PrefixInt.PrefixSize := ⟨3, by decide, by decide⟩

/-- Figures 13 to 17: the octets of a field line representation. -/
def RepLayout (lim : Limits) : Rep → Bytes → Prop
  | .indexed (.static i), bs => ∃ b r, bs = b :: r ∧ 0xC0 ≤ b.toNat ∧ IntRep lim .fieldIndex P6 bs i
  | .indexed (.relative i), bs =>
    ∃ b r, bs = b :: r ∧ 0x80 ≤ b.toNat ∧ b.toNat < 0xC0 ∧ IntRep lim .fieldIndex P6 bs i
  | .indexed (.postBase i), bs =>
    ∃ b r, bs = b :: r ∧ 0x10 ≤ b.toNat ∧ b.toNat < 0x20 ∧ IntRep lim .fieldIndex P4 bs i
  | .literalRef n ref v, bs => ∃ b r1 r2, bs = r1 ++ r2 ∧ r1.head? = some b ∧
      (match ref with
       | .static i => 0x40 ≤ b.toNat ∧ b.toNat < 0x80 ∧ b.toNat / 0x10 % 2 = 1 ∧
           n = (b.toNat / 0x20 % 2 == 1) ∧ IntRep lim .fieldIndex P4 r1 i
       | .relative i => 0x40 ≤ b.toNat ∧ b.toNat < 0x80 ∧ b.toNat / 0x10 % 2 = 0 ∧
           n = (b.toNat / 0x20 % 2 == 1) ∧ IntRep lim .fieldIndex P4 r1 i
       | .postBase i => b.toNat < 0x10 ∧ n = (b.toNat / 0x08 % 2 == 1) ∧ IntRep lim .fieldIndex P3 r1 i) ∧
      StrLayout lim 8 P7 r2 v
  | .literal n name v, bs => ∃ b r1 r2, bs = r1 ++ r2 ∧ r1.head? = some b ∧ 0x20 ≤ b.toNat ∧
      b.toNat < 0x40 ∧ n = (b.toNat / 0x10 % 2 == 1) ∧ StrLayout lim 4 P3 r1 name ∧ StrLayout lim 8 P7 r2 v

theorem head_of_layout {lim : Limits} {N : Nat} {M : PrefixInt.PrefixSize} {b : UInt8} {bs c rest s : Bytes}
    (he : b :: bs = c ++ rest) (sl : StrLayout lim N M c s) : c.head? = some b := by
  obtain ⟨_, rep, _, rfl, -, hr, -⟩ := sl
  obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_ne_nil (represents_ne_nil hr)
  simp only [List.cons_append, List.append_assoc, List.cons.injEq] at he
  simp [he.1]

theorem parseRep_iff (lim : Limits) (bs rest : Bytes) (rep : Rep) :
    parseRep lim bs = .ok (rep, rest) ↔ ∃ consumed, bs = consumed ++ rest ∧ RepLayout lim rep consumed := by
  constructor
  · intro h
    cases bs with
    | nil => cases h
    | cons b bs =>
      have bound := UInt8.toNat_lt b
      simp only [parseRep] at h
      split at h <;> rename_i c1
      · rcases a : readInt lim .fieldIndex 6 b bs with _ | ⟨x, r⟩ <;> rw [a] at h
        · cases h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨c, he, hh, ir⟩ := (readInt_layout lim .fieldIndex P6 b bs r x).mp a
        obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_ne_nil (represents_ne_nil ir.1)
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        refine ⟨d :: ds, he, ?_⟩
        by_cases e : (d.toNat / 0x40 % 2 == 1) = true
        · simp only [e, ↓reduceIte]; exact ⟨d, ds, rfl, by simp at e; omega, ir⟩
        · simp only [e, Bool.false_eq_true, ↓reduceIte]; exact ⟨d, ds, rfl, c1, by simp at e; omega, ir⟩
      split at h <;> rename_i c2
      · rcases a : readInt lim .fieldIndex 4 b bs with _ | ⟨x, r⟩ <;> rw [a] at h
        · cases h
        simp only at h
        rcases t : readStr8 lim r with _ | ⟨v, r'⟩ <;> rw [t] at h
        · cases h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨c, he1, hh1, ir⟩ := (readInt_layout lim .fieldIndex P4 b bs r x).mp a
        obtain ⟨c', he2, sl⟩ := (readStr8_layout lim r r' v).mp t
        refine ⟨c ++ c', by rw [he1, he2, List.append_assoc], b, c, c', rfl, hh1, ?_, sl⟩
        by_cases e : (b.toNat / 0x10 % 2 == 1) = true
        · simp only [e, ↓reduceIte]; exact ⟨by omega, by omega, by simpa using e, trivial, ir⟩
        · simp only [e, Bool.false_eq_true, ↓reduceIte]
          exact ⟨by omega, by omega, by simp at e; omega, trivial, ir⟩
      split at h <;> rename_i c3
      · rcases a : readStr lim 4 b bs with _ | ⟨n, r⟩ <;> rw [a] at h
        · cases h
        simp only at h
        rcases t : readStr8 lim r with _ | ⟨v, r'⟩ <;> rw [t] at h
        · cases h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨c, he1, sl1⟩ := (readStr_layout lim 4 P3 rfl b bs r n).mp a
        obtain ⟨c', he2, sl2⟩ := (readStr8_layout lim r r' v).mp t
        exact ⟨c ++ c', by rw [he1, he2, List.append_assoc], b, c, c', rfl, head_of_layout he1 sl1, c3,
          by omega, rfl, sl1, sl2⟩
      split at h <;> rename_i c4
      · rcases a : readInt lim .fieldIndex 4 b bs with _ | ⟨x, r⟩ <;> rw [a] at h
        · cases h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨c, he, hh, ir⟩ := (readInt_layout lim .fieldIndex P4 b bs r x).mp a
        obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_ne_nil (represents_ne_nil ir.1)
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        exact ⟨d :: ds, he, d, ds, rfl, c4, by omega, ir⟩
      · rcases a : readInt lim .fieldIndex 3 b bs with _ | ⟨x, r⟩ <;> rw [a] at h
        · cases h
        simp only at h
        rcases t : readStr8 lim r with _ | ⟨v, r'⟩ <;> rw [t] at h
        · cases h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨c, he1, hh1, ir⟩ := (readInt_layout lim .fieldIndex P3 b bs r x).mp a
        obtain ⟨c', he2, sl⟩ := (readStr8_layout lim r r' v).mp t
        exact ⟨c ++ c', by rw [he1, he2, List.append_assoc], b, c, c', rfl, hh1, ⟨by omega, rfl, ir⟩, sl⟩
  · rintro ⟨consumed, rfl, layout⟩
    cases rep with
    | indexed ref =>
      cases ref with
      | static x =>
        obtain ⟨b, r, rfl, c1, ir⟩ := layout
        have := UInt8.toNat_lt b
        have a := (readInt_layout lim .fieldIndex P6 b (r ++ rest) rest x).mpr ⟨b :: r, rfl, rfl, ir⟩
        simp only [List.cons_append, parseRep]
        rw [ite_eq_left (by omega)]
        rw [show readInt lim .fieldIndex 6 b (r ++ rest) = .ok (x, rest) from a]
        have : b.toNat / 0x40 % 2 = 1 := by omega
        simp [this]
      | relative x =>
        obtain ⟨b, r, rfl, c1, c2, ir⟩ := layout
        have a := (readInt_layout lim .fieldIndex P6 b (r ++ rest) rest x).mpr ⟨b :: r, rfl, rfl, ir⟩
        simp only [List.cons_append, parseRep]
        rw [ite_eq_left (by omega)]
        rw [show readInt lim .fieldIndex 6 b (r ++ rest) = .ok (x, rest) from a]
        have : b.toNat / 0x40 % 2 = 0 := by omega
        simp [this]
      | postBase x =>
        obtain ⟨b, r, rfl, c1, c2, ir⟩ := layout
        have a := (readInt_layout lim .fieldIndex P4 b (r ++ rest) rest x).mpr ⟨b :: r, rfl, rfl, ir⟩
        simp only [List.cons_append, parseRep]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        rw [show readInt lim .fieldIndex 4 b (r ++ rest) = .ok (x, rest) from a]
    | literalRef n ref v =>
      obtain ⟨b, r1, r2, rfl, hh, refRule, sl⟩ := layout
      obtain ⟨d, ds, rfl⟩ : ∃ d ds, r1 = d :: ds := by
        cases r1 with
        | nil => cases hh
        | cons d ds => exact ⟨d, ds, rfl⟩
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      have str := (readStr8_layout lim (r2 ++ rest) rest v).mpr ⟨r2, rfl, sl⟩
      simp only [List.cons_append, List.append_assoc, parseRep]
      cases ref with
      | static x =>
        obtain ⟨c1, c2, t, nb, ir⟩ := refRule
        have a := (readInt_layout lim .fieldIndex P4 d (ds ++ (r2 ++ rest)) (r2 ++ rest) x).mpr
          ⟨d :: ds, rfl, rfl, ir⟩
        rw [ite_eq_right (by omega), ite_eq_left c1]
        rw [show readInt lim .fieldIndex 4 d (ds ++ (r2 ++ rest)) = .ok (x, r2 ++ rest) from a]
        simp only [str]
        subst nb
        simp [t]
      | relative x =>
        obtain ⟨c1, c2, t, nb, ir⟩ := refRule
        have a := (readInt_layout lim .fieldIndex P4 d (ds ++ (r2 ++ rest)) (r2 ++ rest) x).mpr
          ⟨d :: ds, rfl, rfl, ir⟩
        rw [ite_eq_right (by omega), ite_eq_left c1]
        rw [show readInt lim .fieldIndex 4 d (ds ++ (r2 ++ rest)) = .ok (x, r2 ++ rest) from a]
        simp only [str]
        subst nb
        simp [t]
      | postBase x =>
        obtain ⟨c1, nb, ir⟩ := refRule
        have a := (readInt_layout lim .fieldIndex P3 d (ds ++ (r2 ++ rest)) (r2 ++ rest) x).mpr
          ⟨d :: ds, rfl, rfl, ir⟩
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [show readInt lim .fieldIndex 3 d (ds ++ (r2 ++ rest)) = .ok (x, r2 ++ rest) from a]
        simp only [str]
        subst nb
        rfl
    | literal n name v =>
      obtain ⟨b, r1, r2, rfl, hh, c1, c2, nb, sl1, sl2⟩ := layout
      obtain ⟨d, ds, rfl⟩ : ∃ d ds, r1 = d :: ds := by
        cases r1 with
        | nil => cases hh
        | cons d ds => exact ⟨d, ds, rfl⟩
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      have a := (readStr_layout lim 4 P3 rfl d (ds ++ (r2 ++ rest)) (r2 ++ rest) name).mpr ⟨d :: ds, rfl, sl1⟩
      have str := (readStr8_layout lim (r2 ++ rest) rest v).mpr ⟨r2, rfl, sl2⟩
      simp only [List.cons_append, List.append_assoc, parseRep]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left c1, a]
      simp only [str]
      subst nb
      rfl

/-! ## The Required Insert Count (Section 4.5.1.1)

The prefix carries the Required Insert Count modulo `2 * MaxEntries`. The
decoder's reconstruction gives back the encoder's value whenever the
decoder's insert count is in the window the RFC's algorithm assumes: fewer
than MaxEntries insertions after the Required Insert Count ("the encoder
cannot reference an entry that the decoder has evicted", so the decoder still
holds the referenced entry), and at most MaxEntries before it (the encoder
cannot have more unacknowledged insertions than its table holds). -/

theorem decodeRequiredInsertCount_zero (cap total : Nat) :
    decodeRequiredInsertCount cap total (encodeRequiredInsertCount cap 0) = some 0 := by
  simp [decodeRequiredInsertCount, encodeRequiredInsertCount]

theorem decodeRequiredInsertCount_encode (cap total ric : Nat) (hM : 0 < maxEntries cap)
    (hpos : 0 < ric) (lo : total < ric + maxEntries cap) (hi : ric ≤ total + maxEntries cap) :
    decodeRequiredInsertCount cap total (encodeRequiredInsertCount cap ric) = some ric := by
  unfold decodeRequiredInsertCount encodeRequiredInsertCount
  simp only [Nat.ne_of_gt hpos, ↓reduceIte]
  generalize hMe : maxEntries cap = M at hM lo hi ⊢
  have hF : 0 < 2 * M := by omega
  have big : M < 2 * M := by omega
  generalize hFv : 2 * M = F at hF big ⊢
  have hr : ric % F < F := Nat.mod_lt _ hF
  have hq := Nat.div_add_mod ric F
  have hw1 : (total + M) / F * F ≤ total + M := Nat.div_mul_le_self _ _
  have hw2 : total + M < (total + M) / F * F + F := Nat.lt_div_mul_add hF
  generalize hqv : ric / F = q at hq
  generalize hwv : (total + M) / F = w at hw1 hw2
  generalize hrv : ric % F = r at hr hq
  rw [Nat.mul_comm] at hq
  have qw : q ≤ w := by
    have : q * F < (w + 1) * F := by rw [Nat.succ_mul]; omega
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right this)
  have wq : w < q + 2 := by
    have : w * F < (q + 2) * F := by
      rw [show q + 2 = (q + 1) + 1 from rfl, Nat.succ_mul, Nat.succ_mul]; omega
    exact Nat.lt_of_mul_lt_mul_right this
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rcases Nat.lt_or_ge q w with lt | ge
  · have e : w = q + 1 := by omega
    subst e
    have : (q + 1) * F = q * F + F := Nat.succ_mul _ _
    rw [this, ite_eq_left (by omega), ite_eq_right (by omega)]
    simp only
    rw [ite_eq_right (by omega)]
    congr 1; omega
  · have e : w = q := by omega
    subst e
    rw [ite_eq_right (by omega)]
    simp only
    rw [ite_eq_right (by omega)]
    congr 1

end Qpack.Properties

end

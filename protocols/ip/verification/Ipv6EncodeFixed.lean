import Ipv6EncodeRun
import Ipv6Write

/-! # The IPv6 fixed header that `ipv6::put_fixed` writes, read back by `rfc/ip`

* `fixed_fields`: the forty octets `Ipv6EncodeRun.fixedU8` gives for a header
  with Payload Length `field`, followed by any octets, are read back by
  `rfc/ip` as the header's own fields and the Payload Length.
* `fixed_of_bytes`: any octets of forty or more whose Version is 6 are the
  forty octets `fixedU8` writes for some header, with the Payload Length they
  carry. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

set_option autoImplicit false

namespace Ipv6EncodeFixed

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-! ## Octets of a concatenation -/

theorem byteAt_app_left (p q : List UInt8) (i : Nat) (h : i < p.length) :
    byteAt (p ++ q) i = byteAt p i := by
  unfold byteAt
  rw [List.getElem?_append_left h]

theorem byteAt_app_k (p q : List UInt8) (k i : Nat) (hk : p.length = k) :
    byteAt (p ++ q) (k + i) = byteAt q i := by
  subst hk
  unfold byteAt
  simp [List.getElem?_append_right]

theorem beNat_app_left (p q : List UInt8) (a n : Nat) (h : a + n ≤ p.length) :
    beNat (p ++ q) a n = beNat p a n := by
  unfold beNat
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [byteAt_app_left p q (a + n) (by omega)]

theorem beNat_app_k (p q : List UInt8) (k i n : Nat) (hk : p.length = k) :
    beNat (p ++ q) (k + i) n = beNat q i n := by
  subst hk
  unfold beNat
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [show p.length + i + n = p.length + (i + n) by omega,
      byteAt_app_k p q p.length (i + n) rfl]

theorem byteAt_take_drop (b : List UInt8) (a n i : Nat) (hi : i < n) :
    byteAt ((b.drop a).take n) i = byteAt b (a + i) := by
  unfold byteAt
  simp [List.getElem?_drop, hi]

/-! ## Octets of the wire form of a number -/

theorem byteAt_beBytes (n v i : Nat) (hi : i < n) :
    byteAt (wire (Wire.beBytes n v)) i = v / 256 ^ (n - 1 - i) % 256 := by
  have hi' : i < (Wire.beBytes n v).length := by
    rw [Wire.length_beBytes]
    exact hi
  rw [Ipv6Write.byteAt_w _ _ hi', getElem!_pos _ i hi']
  have g := Wire.beBytes_getElem? n v i hi
  rw [List.getElem?_eq_getElem hi'] at g
  rw [Option.some.inj g, Wire.byte_val]

theorem byteAt_pair0 (a b : U8) : byteAt (wire [a, b]) 0 = a.val := by
  rw [Ipv6Write.byteAt_w [a, b] 0 (by simp)]
  simp

theorem byteAt_pair1 (a b : U8) : byteAt (wire [a, b]) 1 = b.val := by
  rw [Ipv6Write.byteAt_w [a, b] 1 (by simp)]
  simp

theorem wire_byte_eq (x : UInt8) : UInt8.ofBitVec (UScalar.bv (Wire.byte x.toNat)) = x := by
  show UInt8.ofNat x.toNat = x
  simp

theorem wire_byteList (l : List UInt8) : (wire (l.map (fun x => Wire.byte x.toNat))) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, ih, wire_byte_eq]

theorem u32_val_of_lt (n : Nat) (h : n < 4294967296) : (⟨BitVec.ofNat 32 n⟩ : U32).val = n := by
  show (BitVec.ofNat 32 n).toNat = n
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_eq h (by norm_num))

theorem u128_val_of_lt (n : Nat) (h : n < 2 ^ 128) :
    (⟨BitVec.ofNat 128 n⟩ : U128).val = n := by
  show (BitVec.ofNat 128 n).toNat = n
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_eq h (by norm_num))

/-! ## The fixed header as five blocks

`fixedWire w field nh hl s d rest` is the octets `fixedU8` writes (its Traffic
Class and Flow Label given as the first word `w`), followed by `rest`. -/

/-- The fixed header's octets, then `rest`, block by block: the first word
(four octets), the Payload Length (two), Next Header and Hop Limit (two), the
Source and Destination Addresses (sixteen each). -/
def fixedWire (w field : Nat) (nh hl : U8) (s d : Nat) (rest : List UInt8) : List UInt8 :=
  (((wire (Wire.beBytes 4 w)) ++ (wire (Wire.beBytes 2 field))) ++ (wire [nh, hl])) ++
    ((wire (Wire.beBytes 16 s)) ++ ((wire (Wire.beBytes 16 d)) ++ rest))

theorem fixed_split (header : ipv6.Outgoing) (field : Nat) (rest : List UInt8) :
    (wire (Ipv6EncodeRun.fixedU8 header field)) ++ rest =
      fixedWire (1610612736 + header.traffic_class.val * 2 ^ 20 + header.flow_label.val) field
        header.next_header header.hop_limit header.source.val header.destination.val rest := by
  simp [fixedWire, Ipv6EncodeRun.fixedU8, List.map_append, List.append_assoc]

/-! ## Reading a block of `((A ++ B) ++ C) ++ Q` -/

theorem seg_A (A B C Q : List UInt8) (i : Nat) (hi : i < A.length) :
    byteAt (((A ++ B) ++ C) ++ Q) i = byteAt A i := by
  rw [byteAt_app_left ((A ++ B) ++ C) Q i (by simp only [List.length_append]; omega),
    byteAt_app_left (A ++ B) C i (by simp only [List.length_append]; omega),
    byteAt_app_left A B i hi]

theorem seg_B (A B C Q : List UInt8) (j : Nat) (hA : A.length = 4) (hj : j < B.length) :
    byteAt (((A ++ B) ++ C) ++ Q) (4 + j) = byteAt B j := by
  rw [byteAt_app_left ((A ++ B) ++ C) Q (4 + j) (by simp only [List.length_append]; omega),
    byteAt_app_left (A ++ B) C (4 + j) (by simp only [List.length_append]; omega)]
  exact byteAt_app_k A B 4 j hA

theorem seg_C (A B C Q : List UInt8) (k : Nat) (hA : A.length = 4) (hB : B.length = 2)
    (hk : k < C.length) :
    byteAt (((A ++ B) ++ C) ++ Q) (6 + k) = byteAt C k := by
  rw [byteAt_app_left ((A ++ B) ++ C) Q (6 + k) (by simp only [List.length_append]; omega)]
  exact byteAt_app_k (A ++ B) C 6 k (by simp only [List.length_append]; omega)

theorem seg_D (A B C D Q : List UInt8) (j : Nat) (hA : A.length = 4) (hB : B.length = 2)
    (hC : C.length = 2) (hj : j < D.length) :
    byteAt (((A ++ B) ++ C) ++ (D ++ Q)) (8 + j) = byteAt D j := by
  rw [byteAt_app_k ((A ++ B) ++ C) (D ++ Q) 8 j (by simp only [List.length_append]; omega)]
  exact byteAt_app_left D Q j hj

theorem seg_E (A B C D E Q : List UInt8) (j : Nat) (hA : A.length = 4) (hB : B.length = 2)
    (hC : C.length = 2) (hD : D.length = 16) (hj : j < E.length) :
    byteAt (((A ++ B) ++ C) ++ (D ++ (E ++ Q))) (8 + (16 + j)) = byteAt E j := by
  rw [byteAt_app_k ((A ++ B) ++ C) (D ++ (E ++ Q)) 8 (16 + j)
      (by simp only [List.length_append]; omega),
    byteAt_app_k D (E ++ Q) 16 j hD]
  exact byteAt_app_left E Q j hj

/-! ## The fields, from the blocks -/

/-- The Traffic Class octets of a word: the two octets at offsets 0 and 1 of
`u`'s wire form (`u` the word's upper 24 bits) give `u / 16` mod 256. -/
theorem tc_digits (u B0 B1 : Nat) (h0 : B0 = u / 256 % 256)
    (h1 : B1 = u % 256) : (B0 * 256 + B1) / 16 % 256 = u / 16 % 256 := by
  omega

theorem fields_gen (A B C D E Q : List UInt8) (w field s d : Nat) (nh hl : U8)
    (hA : A.length = 4) (hB : B.length = 2) (hC : C.length = 2) (hD : D.length = 16)
    (hE : E.length = 16) (hw : w < 4294967296)
    (hA0 : byteAt A 0 = w / 16777216 % 256) (hA1 : byteAt A 1 = w / 65536 % 256)
    (hAn : beNat A 0 4 = w) (hBn : beNat B 0 2 = field)
    (hC0 : byteAt C 0 = nh.val) (hC1 : byteAt C 1 = hl.val)
    (hDn : beNat D 0 16 = s) (hEn : beNat E 0 16 = d) :
    v6Version (((A ++ B) ++ C) ++ (D ++ (E ++ Q))) = w / 268435456 ∧
    v6TrafficClass (((A ++ B) ++ C) ++ (D ++ (E ++ Q))) = w / 1048576 % 256 ∧
    v6FlowLabel (((A ++ B) ++ C) ++ (D ++ (E ++ Q))) = w % 1048576 ∧
    v6PayloadLength (((A ++ B) ++ C) ++ (D ++ (E ++ Q))) = field ∧
    v6NextHeader (((A ++ B) ++ C) ++ (D ++ (E ++ Q))) = nh.val ∧
    v6HopLimit (((A ++ B) ++ C) ++ (D ++ (E ++ Q))) = hl.val ∧
    v6Src (((A ++ B) ++ C) ++ (D ++ (E ++ Q))) = s ∧
    v6Dst (((A ++ B) ++ C) ++ (D ++ (E ++ Q))) = d := by
  have hP : ((A ++ B) ++ C).length = 8 := by
    simp only [List.length_append]
    omega
  have hAB : (A ++ B).length = 6 := by
    simp only [List.length_append]
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold v6Version
    rw [seg_A A B C (D ++ (E ++ Q)) 0 (by omega), hA0,
      Nat.mod_eq_of_lt (by omega : w / 16777216 < 256)]
    omega
  · unfold v6TrafficClass
    rw [Ipv6Write.be16_eq, seg_A A B C (D ++ (E ++ Q)) 0 (by omega),
      seg_A A B C (D ++ (E ++ Q)) (0 + 1) (by omega)]
    have hk1 : w / 1048576 = w / 65536 / 16 := by omega
    have hk2 : w / 16777216 = w / 65536 / 256 := by omega
    rw [hk1]
    exact tc_digits (w / 65536) _ _ (by rw [hA0, hk2]) hA1
  · unfold v6FlowLabel be32
    rw [show (2:ℕ) ^ 20 = 1048576 by norm_num,
      beNat_app_left ((A ++ B) ++ C) (D ++ (E ++ Q)) 0 4 (by simp only [List.length_append]; omega),
      beNat_app_left (A ++ B) C 0 4 (by simp only [List.length_append]; omega),
      beNat_app_left A B 0 4 (by omega), hAn]
  · unfold v6PayloadLength be16
    have e1 : beNat (A ++ B) 4 2 = beNat B 0 2 := beNat_app_k A B 4 0 2 hA
    rw [beNat_app_left ((A ++ B) ++ C) (D ++ (E ++ Q)) 4 2
        (by simp only [List.length_append]; omega),
      beNat_app_left (A ++ B) C 4 2 (by simp only [List.length_append]; omega), e1, hBn]
  · unfold v6NextHeader
    have e0 : byteAt ((A ++ B) ++ C) 6 = byteAt C 0 := byteAt_app_k (A ++ B) C 6 0 hAB
    rw [byteAt_app_left ((A ++ B) ++ C) (D ++ (E ++ Q)) 6
        (by simp only [List.length_append]; omega), e0, hC0]
  · unfold v6HopLimit
    have e1 : byteAt ((A ++ B) ++ C) 7 = byteAt C 1 := byteAt_app_k (A ++ B) C 6 1 hAB
    rw [byteAt_app_left ((A ++ B) ++ C) (D ++ (E ++ Q)) 7
        (by simp only [List.length_append]; omega), e1, hC1]
  · unfold v6Src
    have e0 : beNat (((A ++ B) ++ C) ++ (D ++ (E ++ Q))) 8 16 = beNat (D ++ (E ++ Q)) 0 16 :=
      beNat_app_k ((A ++ B) ++ C) (D ++ (E ++ Q)) 8 0 16 hP
    rw [e0, beNat_app_left D (E ++ Q) 0 16 (by omega), hDn]
  · unfold v6Dst
    have e0 : beNat (((A ++ B) ++ C) ++ (D ++ (E ++ Q))) 24 16 =
        beNat (D ++ (E ++ Q)) 16 16 :=
      beNat_app_k ((A ++ B) ++ C) (D ++ (E ++ Q)) 8 16 16 hP
    have e1 : beNat (D ++ (E ++ Q)) 16 16 = beNat (E ++ Q) 0 16 :=
      beNat_app_k D (E ++ Q) 16 0 16 hD
    rw [e0, e1, beNat_app_left E Q 0 16 (by omega), hEn]

theorem fixedWire_fields (w field : Nat) (nh hl : U8) (s d : Nat) (rest : List UInt8)
    (hw : w < 256 ^ 4) (hf : field < 256 ^ 2) (hs : s < 256 ^ 16) (hd : d < 256 ^ 16) :
    v6Version (fixedWire w field nh hl s d rest) = w / 268435456 ∧
    v6TrafficClass (fixedWire w field nh hl s d rest) = w / 1048576 % 256 ∧
    v6FlowLabel (fixedWire w field nh hl s d rest) = w % 1048576 ∧
    v6PayloadLength (fixedWire w field nh hl s d rest) = field ∧
    v6NextHeader (fixedWire w field nh hl s d rest) = nh.val ∧
    v6HopLimit (fixedWire w field nh hl s d rest) = hl.val ∧
    v6Src (fixedWire w field nh hl s d rest) = s ∧
    v6Dst (fixedWire w field nh hl s d rest) = d := by
  unfold fixedWire
  exact fields_gen (wire (Wire.beBytes 4 w)) (wire (Wire.beBytes 2 field)) (wire [nh, hl])
    (wire (Wire.beBytes 16 s)) (wire (Wire.beBytes 16 d)) rest w field s d nh hl
    (by simp) (by simp) (by simp) (by simp) (by simp)
    (lt_of_lt_of_eq hw (by norm_num))
    ((byteAt_beBytes 4 w 0 (by norm_num)).trans (by norm_num))
    ((byteAt_beBytes 4 w 1 (by norm_num)).trans (by norm_num))
    (Ipv6Write.beNat_wire_beBytes 4 w hw)
    (Ipv6Write.beNat_wire_beBytes 2 field hf)
    (byteAt_pair0 nh hl) (byteAt_pair1 nh hl)
    (Ipv6Write.beNat_wire_beBytes 16 s hs) (Ipv6Write.beNat_wire_beBytes 16 d hd)

/-! ## `fixed_fields` -/

theorem fixed_fields (header : ipv6.Outgoing) (field : Nat) (rest : Bytes)
    (hfl : header.flow_label.val < 2 ^ 20) (hf : field < 65536) :
    v6Version ((wire (Ipv6EncodeRun.fixedU8 header field)) ++ rest) = 6 ∧
    v6TrafficClass ((wire (Ipv6EncodeRun.fixedU8 header field)) ++ rest) = header.traffic_class.val ∧
    v6FlowLabel ((wire (Ipv6EncodeRun.fixedU8 header field)) ++ rest) = header.flow_label.val ∧
    v6PayloadLength ((wire (Ipv6EncodeRun.fixedU8 header field)) ++ rest) = field ∧
    v6NextHeader ((wire (Ipv6EncodeRun.fixedU8 header field)) ++ rest) = header.next_header.val ∧
    v6HopLimit ((wire (Ipv6EncodeRun.fixedU8 header field)) ++ rest) = header.hop_limit.val ∧
    v6Src ((wire (Ipv6EncodeRun.fixedU8 header field)) ++ rest) = header.source.val ∧
    v6Dst ((wire (Ipv6EncodeRun.fixedU8 header field)) ++ rest) = header.destination.val := by
  have e20 : (2:ℕ) ^ 20 = 1048576 := by norm_num
  have hflv : header.flow_label.val < 1048576 := lt_of_lt_of_eq hfl e20
  have htc : header.traffic_class.val < 256 := Ipv6Write.bits_lt header.traffic_class
  have hs2 : header.source.val < 2 ^ 128 := by
    have := header.source.hBounds
    simp only [UScalarTy.U128_numBits_eq] at this
    exact this
  have hd2 : header.destination.val < 2 ^ 128 := by
    have := header.destination.hBounds
    simp only [UScalarTy.U128_numBits_eq] at this
    exact this
  have hs : header.source.val < 256 ^ 16 := lt_of_lt_of_eq hs2 (by norm_num)
  have hd : header.destination.val < 256 ^ 16 := lt_of_lt_of_eq hd2 (by norm_num)
  have hw : 1610612736 + header.traffic_class.val * 1048576 + header.flow_label.val < 256 ^ 4 := by
    rw [show (256:ℕ) ^ 4 = 4294967296 by norm_num]
    omega
  have hf' : field < 256 ^ 2 := by
    rw [show (256:ℕ) ^ 2 = 65536 by norm_num]
    exact hf
  rw [fixed_split, e20]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := fixedWire_fields _ field header.next_header
    header.hop_limit header.source.val header.destination.val rest hw hf' hs hd
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  refine ⟨by omega, by omega, by omega, rfl, rfl, rfl, rfl, rfl⟩

/-! ## `fixed_of_bytes` -/

/-- A list of `n` octets whose octets are those of `b` below `n` is the first `n` of `b`. -/
theorem list_eq_take_of_byteAt (L b : List UInt8) (n : Nat) (hL : L.length = n)
    (hb : n ≤ b.length) (h : ∀ i < n, byteAt L i = byteAt b i) : L = b.take n := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · have hLi : i < L.length := by omega
    have hbi : i < b.length := by omega
    have e2 : L[i].toNat = b[i].toNat := by
      simpa [byteAt, List.getElem?_eq_getElem hLi, List.getElem?_eq_getElem hbi] using h i hi
    have e3 : L[i] = b[i] := UInt8.toNat_inj.mp e2
    simp only [List.getElem?_take, hi, ↓reduceIte]
    rw [List.getElem?_eq_getElem hLi, List.getElem?_eq_getElem hbi, e3]
  · have hLi : L.length ≤ i := by omega
    simp only [List.getElem?_take, hi, ↓reduceIte]
    exact List.getElem?_eq_none hLi

/-- The octets of the blocks `((A ++ B) ++ C) ++ (D ++ (E ++ Q))`, block by block,
equal the octets of `b` at the offsets a fixed header has. -/
theorem octets_gen (A B C D E Q b : List UInt8)
    (hA : A.length = 4) (hB : B.length = 2) (hC : C.length = 2) (hD : D.length = 16)
    (hE : E.length = 16)
    (hA' : ∀ i < 4, byteAt A i = byteAt b i) (hB' : ∀ i < 2, byteAt B i = byteAt b (4 + i))
    (hC' : ∀ i < 2, byteAt C i = byteAt b (6 + i))
    (hD' : ∀ i < 16, byteAt D i = byteAt b (8 + i))
    (hE' : ∀ i < 16, byteAt E i = byteAt b (24 + i)) :
    ∀ i < 40, byteAt (((A ++ B) ++ C) ++ (D ++ (E ++ Q))) i = byteAt b i := by
  intro i hi
  by_cases h4 : i < 4
  · rw [seg_A A B C (D ++ (E ++ Q)) i (by omega)]
    exact hA' i h4
  by_cases h6 : i < 6
  · obtain ⟨j, rfl⟩ : ∃ j, i = 4 + j := ⟨i - 4, by omega⟩
    rw [seg_B A B C (D ++ (E ++ Q)) j hA (by omega)]
    exact hB' j (by omega)
  by_cases h8 : i < 8
  · obtain ⟨j, rfl⟩ : ∃ j, i = 6 + j := ⟨i - 6, by omega⟩
    rw [seg_C A B C (D ++ (E ++ Q)) j hA hB (by omega)]
    exact hC' j (by omega)
  by_cases h24 : i < 24
  · obtain ⟨j, rfl⟩ : ∃ j, i = 8 + j := ⟨i - 8, by omega⟩
    rw [seg_D A B C D (E ++ Q) j hA hB hC (by omega)]
    exact hD' j (by omega)
  obtain ⟨j, rfl⟩ : ∃ j, i = 24 + j := ⟨i - 24, by omega⟩
  have e := seg_E A B C D E Q j hA hB hC hD (by omega)
  rw [show 8 + (16 + j) = 24 + j by omega] at e
  rw [e]
  exact hE' j (by omega)

theorem fixed_of_bytes (b : Bytes) (h40 : 40 ≤ b.length) (hv : v6Version b = 6) :
    ∃ header : ipv6.Outgoing, header.flow_label.val < 2 ^ 20 ∧
      header.next_header.val = v6NextHeader b ∧
      (wire (Ipv6EncodeRun.fixedU8 header (v6PayloadLength b))) = b.take 40 := by
  have hB : ∀ i, byteAt b i < 256 := fun i => Ipv6Write.byteAt_lt b i
  have hb1 := hB 1
  have hb2 := hB 2
  have hb3 := hB 3
  have hb4 := hB 4
  have hb5 := hB 5
  have hv' : byteAt b 0 / 16 = 6 := by
    unfold v6Version at hv
    exact hv
  have e20 : (2:ℕ) ^ 20 = 1048576 := by norm_num
  -- the first word, read as a number
  obtain ⟨X, hX⟩ : ∃ X, X = be32 b 0 := ⟨_, rfl⟩
  have hXe : X = ((byteAt b 0 * 256 + byteAt b 1) * 256 + byteAt b 2) * 256 + byteAt b 3 := by
    rw [hX]
    simp only [Ipv6Write.be32_eq, Nat.zero_add]
  have hX6 : X / 268435456 = 6 := by omega
  have hW0 : 1610612736 + (X / 1048576) % 256 * 1048576 + X % 1048576 = X := by omega
  have hf : v6PayloadLength b = byteAt b 4 * 256 + byteAt b 5 := by
    simp [v6PayloadLength, Ipv6Write.be16_eq]
  -- the addresses, as numbers whose wire form is the octets of `b`
  obtain ⟨Ls, hLs⟩ : ∃ L : List U8, L = ((b.drop 8).take 16).map (fun x => Wire.byte x.toNat) :=
    ⟨_, rfl⟩
  obtain ⟨Ls2, hLs2⟩ : ∃ L : List U8,
      L = ((b.drop 24).take 16).map (fun x => Wire.byte x.toNat) := ⟨_, rfl⟩
  have hLen : Ls.length = 16 := by
    rw [hLs]
    simp only [List.length_map, List.length_take, List.length_drop]
    omega
  have hLen2 : Ls2.length = 16 := by
    rw [hLs2]
    simp only [List.length_map, List.length_take, List.length_drop]
    omega
  obtain ⟨s, hs_def⟩ : ∃ s, s = Wire.beNat Ls := ⟨_, rfl⟩
  obtain ⟨d, hd_def⟩ : ∃ d, d = Wire.beNat Ls2 := ⟨_, rfl⟩
  have hsbs : Wire.beBytes 16 s = Ls := by
    have h := Wire.beBytes_beNat Ls
    rw [hLen] at h
    rw [hs_def]
    exact h
  have hdbs : Wire.beBytes 16 d = Ls2 := by
    have h := Wire.beBytes_beNat Ls2
    rw [hLen2] at h
    rw [hd_def]
    exact h
  have hsbound : s < 256 ^ 16 := by
    have h := Wire.beNat_beBytes 16 s
    rw [hsbs, ← hs_def] at h
    have hlt := Nat.mod_lt s (show 256 ^ 16 > 0 by norm_num)
    rw [← h] at hlt
    exact hlt
  have hdbound : d < 256 ^ 16 := by
    have h := Wire.beNat_beBytes 16 d
    rw [hdbs, ← hd_def] at h
    have hlt := Nat.mod_lt d (show 256 ^ 16 > 0 by norm_num)
    rw [← h] at hlt
    exact hlt
  have hsW : (wire (Wire.beBytes 16 s)) = (b.drop 8).take 16 := by
    rw [hsbs, hLs, wire_byteList]
  have hdW : (wire (Wire.beBytes 16 d)) = (b.drop 24).take 16 := by
    rw [hdbs, hLs2, wire_byteList]
  -- the header
  obtain ⟨tc, htc⟩ : ∃ t : U8, t = Wire.byte ((X / 1048576) % 256) := ⟨_, rfl⟩
  obtain ⟨fl, hfl⟩ : ∃ t : U32, t = ⟨BitVec.ofNat 32 (X % 1048576)⟩ := ⟨_, rfl⟩
  obtain ⟨nh, hnh⟩ : ∃ t : U8, t = Wire.byte (byteAt b 6) := ⟨_, rfl⟩
  obtain ⟨hl, hhl⟩ : ∃ t : U8, t = Wire.byte (byteAt b 7) := ⟨_, rfl⟩
  obtain ⟨sU, hsU⟩ : ∃ t : U128, t = ⟨BitVec.ofNat 128 s⟩ := ⟨_, rfl⟩
  obtain ⟨dU, hdU⟩ : ∃ t : U128, t = ⟨BitVec.ofNat 128 d⟩ := ⟨_, rfl⟩
  obtain ⟨hdr, hdr_def⟩ : ∃ h : ipv6.Outgoing, h = ⟨tc, fl, nh, hl, sU, dU⟩ := ⟨_, rfl⟩
  have hT : hdr.traffic_class.val = (X / 1048576) % 256 := by
    rw [hdr_def]
    show tc.val = _
    rw [htc, Wire.byte_val, Nat.mod_mod]
  have hFL : hdr.flow_label.val = X % 1048576 := by
    rw [hdr_def]
    show fl.val = _
    rw [hfl]
    exact u32_val_of_lt _ (lt_trans (Nat.mod_lt X (by norm_num)) (by norm_num))
  have hS : hdr.source.val = s := by
    rw [hdr_def]
    show sU.val = _
    rw [hsU]
    exact u128_val_of_lt s (lt_of_lt_of_eq hsbound (by norm_num))
  have hD : hdr.destination.val = d := by
    rw [hdr_def]
    show dU.val = _
    rw [hdU]
    exact u128_val_of_lt d (lt_of_lt_of_eq hdbound (by norm_num))
  have hNH : hdr.next_header.val = byteAt b 6 := by
    rw [hdr_def]
    show nh.val = _
    rw [hnh, Wire.byte_val]
    exact Nat.mod_eq_of_lt (hB 6)
  have hHL : hdr.hop_limit.val = byteAt b 7 := by
    rw [hdr_def]
    show hl.val = _
    rw [hhl, Wire.byte_val]
    exact Nat.mod_eq_of_lt (hB 7)
  have hlt20 : hdr.flow_label.val < 2 ^ 20 := by
    rw [hFL, e20]
    exact Nat.mod_lt _ (by norm_num)
  -- the octets, block by block
  have hA' : ∀ i < 4, byteAt (wire (Wire.beBytes 4 X)) i = byteAt b i := by
    intro i hi
    rw [byteAt_beBytes 4 X i hi]
    interval_cases i <;> norm_num <;> omega
  have hB' : ∀ i < 2, byteAt (wire (Wire.beBytes 2 (v6PayloadLength b))) i = byteAt b (4 + i) := by
    intro i hi
    rw [byteAt_beBytes 2 (v6PayloadLength b) i hi, hf]
    interval_cases i <;> norm_num <;> omega
  have hC' : ∀ i < 2, byteAt (wire [hdr.next_header, hdr.hop_limit]) i = byteAt b (6 + i) := by
    intro i hi
    interval_cases i
    · rw [byteAt_pair0]
      exact hNH
    · rw [byteAt_pair1]
      exact hHL
  have hD' : ∀ i < 16, byteAt (wire (Wire.beBytes 16 s)) i = byteAt b (8 + i) := by
    intro i hi
    rw [hsW, byteAt_take_drop b 8 16 i hi]
  have hE' : ∀ i < 16, byteAt (wire (Wire.beBytes 16 d)) i = byteAt b (24 + i) := by
    intro i hi
    rw [hdW, byteAt_take_drop b 24 16 i hi]
  have hA_len : (wire (Wire.beBytes 4 X)).length = 4 := by simp
  have hB_len : (wire (Wire.beBytes 2 (v6PayloadLength b))).length = 2 := by simp
  have hC_len : (wire [hdr.next_header, hdr.hop_limit]).length = 2 := by simp
  have hD_len : (wire (Wire.beBytes 16 s)).length = 16 := by simp
  have hE_len : (wire (Wire.beBytes 16 d)).length = 16 := by simp
  have hO := octets_gen _ _ _ _ _ [] b hA_len hB_len hC_len hD_len hE_len hA' hB' hC' hD' hE'
  -- the octets `fixedU8 hdr` writes are the first forty of `b`
  have hsp := fixed_split hdr (v6PayloadLength b) []
  rw [List.append_nil] at hsp
  refine ⟨hdr, hlt20, hNH, ?_⟩
  rw [hsp, hT, hFL, hS, hD, e20, hW0]
  apply list_eq_take_of_byteAt
  · unfold fixedWire
    simp
  · exact h40
  · intro i hi
    unfold fixedWire
    exact hO i hi

#print axioms fixed_fields
#print axioms fixed_of_bytes

end Ipv6EncodeFixed

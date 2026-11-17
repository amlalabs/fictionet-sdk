import ModbusProtoSpec

/-! # Encodings that decode

Every request in the engine's domain (`Spec.Request.Valid`) has an
encoding: `encodeRequest` decodes back to it ([APP] 4.1, 6), with zero Write
Multiple Coils padding. -/

namespace Modbus.RoundTrip

open Modbus
open scoped Modbus

/-! ## Bytes and fields -/

theorem u16_eq (n : Nat) : u16 n = [Wire.byte (n / 256), Wire.byte n] := by
  simp [u16, Wire.beBytes]

theorem be16_bytes {n : Nat} (h : n < 65536) : be16 (Wire.byte (n / 256)) (Wire.byte n) = n := by
  have := Wire.beNat_beBytes 2 n
  simp only [Wire.beBytes, pow_one, pow_zero, Nat.div_one] at this
  rw [be16, this]
  exact Nat.mod_eq_of_lt (by norm_num; omega)

theorem byte_val_lt {n : Nat} (h : n < 256) : (Wire.byte n).val = n := by
  rw [Wire.byte_val, Nat.mod_eq_of_lt h]

/-! ## Packed bits ([APP] 6.1, 6.11) -/

theorem bitsVal_lt : ∀ l : List Bool, bitsVal l < 2 ^ l.length
  | [] => by simp [bitsVal]
  | b :: r => by
    have := bitsVal_lt r
    simp only [bitsVal, List.length_cons, pow_succ]
    split <;> omega

/-- The bits of `bitsVal l`, LSB first, are `l` and then zeros. -/
theorem bits_of_bitsVal : ∀ (l : List Bool) (k : Nat), l.length ≤ k →
    (List.range k).map (fun i => bitsVal l / 2 ^ i % 2 == 1) = l ++ List.replicate (k - l.length) false
  | l, 0, h => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rfl
  | [], k + 1, _ => by
    simp only [bitsVal, Nat.zero_div, Nat.zero_mod, List.length_nil, Nat.sub_zero, List.nil_append]
    rw [List.map_const', List.length_range]
    simp
  | b :: r, k + 1, h => by
    simp only [List.length_cons] at h
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have ih := bits_of_bitsVal r k (by omega)
    have hhead : (bitsVal (b :: r) / 2 ^ 0 % 2 == 1) = b := by
      simp only [bitsVal, pow_zero, Nat.div_one]
      cases b <;> simp [Nat.add_mul_mod_self_left]
    have htail : (fun i => bitsVal (b :: r) / 2 ^ i % 2 == 1) ∘ Nat.succ =
        (fun i => bitsVal r / 2 ^ i % 2 == 1) := by
      funext i
      simp only [Function.comp_apply, bitsVal, pow_succ]
      congr 2
      rw [Nat.mul_comm (2 ^ i) 2, ← Nat.div_div_eq_div_mul]
      congr 1
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    rw [hhead, htail, ih]
    simp

theorem bitsOfByte_bitsVal (l : List Bool) (h : l.length ≤ 8) :
    bitsOfByte (Wire.byte (bitsVal l)) = l ++ List.replicate (8 - l.length) false := by
  have hlt : bitsVal l < 256 := by
    have := bitsVal_lt l
    have : 2 ^ l.length ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) h
    omega
  unfold bitsOfByte bitOf
  rw [byte_val_lt hlt]
  exact bits_of_bitsVal l 8 h

/-- The padding after `n` bits, to a whole number of bytes. -/
def pad (n : Nat) : Nat := 8 * ceil8 n - n

theorem unpack_packAux : ∀ (n : Nat) (bs : List Bool), bs.length ≤ 8 * n →
    unpackBits (packBitsAux n bs) = bs ++ List.replicate (pad bs.length) false
  | 0, bs, h => by
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rfl
  | n + 1, [], _ => rfl
  | n + 1, b :: r, h => by
    simp only [packBitsAux, unpackBits, List.flatMap_cons]
    have hb : ((b :: r).drop 8).length ≤ 8 * n := by
      simp only [List.length_drop, List.length_cons] at h ⊢
      omega
    have ih := unpack_packAux n ((b :: r).drop 8) hb
    unfold unpackBits at ih
    rw [ih, bitsOfByte_bitsVal _ (by simp)]
    by_cases hl : (b :: r).length ≤ 8
    · rw [List.take_of_length_le hl, List.drop_eq_nil_of_le hl]
      simp only [List.length_nil, List.nil_append, List.append_assoc]
      congr 2
      simp only [pad, ceil8, List.length_cons] at hl ⊢
      rw [← List.replicate_add]
      congr 1
      omega
    · rw [← List.append_assoc, List.length_take, List.length_drop]
      have h8 : min 8 (b :: r).length = 8 := by omega
      rw [h8, Nat.sub_self, List.replicate_zero, List.append_nil, List.take_append_drop]
      congr 2
      simp only [pad, ceil8, List.length_cons] at hl ⊢
      omega

theorem unpack_pack (bs : List Bool) :
    unpackBits (packBits bs) = bs ++ List.replicate (pad bs.length) false :=
  unpack_packAux _ _ (by omega)

theorem length_unpackBits (bs : Bytes) : (unpackBits bs).length = 8 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [unpackBits, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rw [ih]; simp [bitsOfByte]; omega

theorem length_packBits (bs : List Bool) : (packBits bs).length = ceil8 bs.length := by
  have h := congrArg List.length (unpack_pack bs)
  rw [length_unpackBits, List.length_append, List.length_replicate] at h
  simp only [pad, ceil8] at h ⊢
  omega

theorem take_unpack_pack (bs : List Bool) : (unpackBits (packBits bs)).take bs.length = bs := by
  rw [unpack_pack, List.take_left' rfl]

theorem paddingZero_pack (bs : List Bool) : paddingZero (packBits bs) bs.length = true := by
  unfold paddingZero
  rw [unpack_pack, List.drop_left' rfl, List.all_eq_true]
  intro x hx
  rw [List.eq_of_mem_replicate hx]
  rfl

/-! ## Registers ([APP] 6.3) -/

theorem length_regsBytes (vs : List Nat) : (regsBytes vs).length = 2 * vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [regsBytes, List.flatMap_cons, List.length_append, Wire.length_beBytes,
      List.length_cons] at ih ⊢
    omega

theorem regsOf_regsBytes : ∀ vs : List Nat, (∀ v ∈ vs, v < 65536) → regsOf (regsBytes vs) = some vs
  | [], _ => rfl
  | v :: vs, h => by
    have ih := regsOf_regsBytes vs (fun x hx => h x (List.mem_cons_of_mem _ hx))
    unfold regsBytes at ih
    simp only [regsBytes, List.flatMap_cons, u16_eq, List.cons_append, List.nil_append, regsOf, ih,
      Option.map_some, be16_bytes (h v List.mem_cons_self)]

/-! ## File sub-requests ([APP] 6.14, 6.15) -/

/-- The bytes of one Read File Record sub-request. -/
def readSubBytes (s : FileReadSub) : Bytes :=
  [s.refType] ++ u16 s.fileNumber ++ u16 s.recordNumber ++ u16 s.recordLength

/-- The bytes of one Write File Record sub-request. -/
def writeSubBytes (s : FileWriteSub) : Bytes :=
  [s.refType] ++ u16 s.fileNumber ++ u16 s.recordNumber ++ u16 s.data.length ++ regsBytes s.data

theorem parseReadSubs_bytes : ∀ subs : List FileReadSub,
    (∀ s ∈ subs, s.fileNumber < 65536 ∧ s.recordNumber < 65536 ∧ s.recordLength < 65536) →
    parseReadSubs (subs.flatMap readSubBytes) = some subs
  | [], _ => rfl
  | s :: ss, h => by
    obtain ⟨hf, hn, hl⟩ := h s List.mem_cons_self
    have ih := parseReadSubs_bytes ss (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.flatMap_cons, readSubBytes, u16_eq, List.cons_append, List.nil_append,
      parseReadSubs, ih, Option.map_some, be16_bytes hf, be16_bytes hn, be16_bytes hl]

@[simp] theorem readSubBytes_length (s : FileReadSub) : (readSubBytes s).length = 7 := by
  simp [readSubBytes, u16_eq]

@[simp] theorem writeSubBytes_length (s : FileWriteSub) :
    (writeSubBytes s).length = 7 + 2 * s.data.length := by
  simp only [writeSubBytes, u16_eq, List.length_append, List.length_cons, List.length_nil,
    length_regsBytes]

theorem length_readSubBytes (subs : List FileReadSub) :
    (subs.flatMap readSubBytes).length = 7 * subs.length := by
  induction subs with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.flatMap_cons, List.length_append, ih, readSubBytes_length, List.length_cons]
    omega

/-- The size of one Write File Record sub-request ([APP] 6.15). -/
def writeSubSize (s : FileWriteSub) : Nat := 7 + 2 * s.data.length

theorem length_writeSubBytes (subs : List FileWriteSub) :
    (subs.flatMap writeSubBytes).length = (subs.map writeSubSize).sum := by
  induction subs with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.flatMap_cons, List.length_append, ih, writeSubBytes_length, List.map_cons,
      List.sum_cons, writeSubSize]

theorem parseWriteSubs_bytes : ∀ (subs : List FileWriteSub) (fuel : Nat), subs.length ≤ fuel →
    (∀ s ∈ subs, s.fileNumber < 65536 ∧ s.recordNumber < 65536 ∧ s.data.length < 65536 ∧
      ∀ v ∈ s.data, v < 65536) →
    parseWriteSubs fuel (subs.flatMap writeSubBytes) = some subs
  | [], fuel, _, _ => by cases fuel <;> rfl
  | s :: ss, fuel + 1, hfuel, h => by
    obtain ⟨hf, hn, hl, hv⟩ := h s List.mem_cons_self
    have ih := parseWriteSubs_bytes ss fuel (by simp at hfuel; omega)
      (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hrest : (regsBytes s.data ++ ss.flatMap writeSubBytes).take (2 * s.data.length) =
        regsBytes s.data := by
      rw [List.take_left' (length_regsBytes _)]
    have hdrop : (regsBytes s.data ++ ss.flatMap writeSubBytes).drop (2 * s.data.length) =
        ss.flatMap writeSubBytes := by
      rw [List.drop_left' (length_regsBytes _)]
    have hlen : ¬ (regsBytes s.data ++ ss.flatMap writeSubBytes).length < 2 * s.data.length := by
      rw [List.length_append, length_regsBytes]; omega
    simp only [List.flatMap_cons, writeSubBytes, u16_eq, List.cons_append, List.nil_append,
      parseWriteSubs, be16_bytes hl, hlen, ↓reduceIte, hrest, hdrop,
      regsOf_regsBytes _ hv, ih, Option.map_some, be16_bytes hf, be16_bytes hn]
  | _ :: _, 0, hfuel, _ => by simp at hfuel

/-! ## Requests ([APP] 6) -/

/-- Every request in the engine's domain decodes from `encodeRequest`
([APP] 4.1, 6). -/
theorem decodeRequestFields_encode (q : Spec.Request) (hq : q.FieldsValid) :
    decodeRequestFields (encodeRequest q.toWire) = .ok q.toWire := by
  cases q with
  | readCoils a n =>
    obtain ⟨ha, hn1, hn2⟩ := hq
    simp only [Spec.Request.toWire, encodeRequest, u16_eq, List.cons_append, List.nil_append]
    rw [show (0x01 : Byte) = Wire.byte 1 from rfl]
    unfold decodeRequestFields
    simp [maxPduLength, readBitsReq, be16_bytes ha, be16_bytes (show n < 65536 by omega),
      Wire.byte_val]
    omega
  | readDiscreteInputs a n =>
    obtain ⟨ha, hn1, hn2⟩ := hq
    simp only [Spec.Request.toWire, encodeRequest, u16_eq, List.cons_append, List.nil_append]
    rw [show (0x02 : Byte) = Wire.byte 2 from rfl]
    unfold decodeRequestFields
    simp [maxPduLength, readBitsReq, be16_bytes ha, be16_bytes (show n < 65536 by omega),
      Wire.byte_val]
    omega
  | readHoldingRegisters a n =>
    obtain ⟨ha, hn1, hn2⟩ := hq
    simp only [Spec.Request.toWire, encodeRequest, u16_eq, List.cons_append, List.nil_append]
    rw [show (0x03 : Byte) = Wire.byte 3 from rfl]
    unfold decodeRequestFields
    simp [maxPduLength, readRegsReq, be16_bytes ha, be16_bytes (show n < 65536 by omega),
      Wire.byte_val]
    omega
  | readInputRegisters a n =>
    obtain ⟨ha, hn1, hn2⟩ := hq
    simp only [Spec.Request.toWire, encodeRequest, u16_eq, List.cons_append, List.nil_append]
    rw [show (0x04 : Byte) = Wire.byte 4 from rfl]
    unfold decodeRequestFields
    simp [maxPduLength, readRegsReq, be16_bytes ha, be16_bytes (show n < 65536 by omega),
      Wire.byte_val]
    omega
  | writeSingleCoil a on =>
    simp only [Spec.Request.FieldsValid] at hq
    simp only [Spec.Request.toWire, encodeRequest, u16_eq, List.cons_append, List.nil_append]
    rw [show (0x05 : Byte) = Wire.byte 5 from rfl]
    cases on with
    | true =>
      rw [show ([0xFF, 0x00] : Bytes) = [Wire.byte (0xFF00 / 256), Wire.byte 0xFF00] from rfl]
      unfold decodeRequestFields
      simp [maxPduLength, be16_bytes hq, be16_bytes (show 0xFF00 < 65536 by omega), Wire.byte_val]
    | false =>
      rw [show (zz : Bytes) = [Wire.byte (0 / 256), Wire.byte 0] from rfl]
      unfold decodeRequestFields
      simp [maxPduLength, be16_bytes hq, be16_bytes (show 0 < 65536 by omega), Wire.byte_val]
  | writeSingleRegister a v =>
    obtain ⟨ha, hv⟩ := hq
    simp only [Spec.Request.toWire, encodeRequest, u16_eq, List.cons_append, List.nil_append]
    rw [show (0x06 : Byte) = Wire.byte 6 from rfl]
    unfold decodeRequestFields
    simp [maxPduLength, be16_bytes ha, be16_bytes hv, Wire.byte_val]
  | writeMultipleCoils a vs =>
    obtain ⟨ha, hn1, hn2⟩ := hq
    have hc : ceil8 vs.length < 256 := by simp only [ceil8]; omega
    simp only [Spec.Request.toWire, encodeRequest, u16_eq, List.cons_append, List.nil_append]
    rw [show (0x0F : Byte) = Wire.byte 15 from rfl]
    unfold decodeRequestFields
    simp [maxPduLength, be16_bytes ha, be16_bytes (show vs.length < 65536 by omega), Wire.byte_val,
      length_packBits, byte_val_lt hc, take_unpack_pack]
    have c1 : ¬ (248 ≤ ceil8 vs.length) := by simp only [ceil8]; omega
    have c2 : ¬ (1 ≤ vs.length → 1968 < vs.length) := fun h => absurd (h hn1) (by omega)
    simp only [c1, c2, ↓reduceIte]
  | writeMultipleRegisters a vs =>
    obtain ⟨ha, hn1, hn2, hv⟩ := hq
    simp only [Spec.Request.toWire, encodeRequest, u16_eq, List.cons_append, List.nil_append]
    rw [show (0x10 : Byte) = Wire.byte 16 from rfl]
    unfold decodeRequestFields
    simp [maxPduLength, be16_bytes ha, be16_bytes (show vs.length < 65536 by omega), Wire.byte_val,
      length_regsBytes, byte_val_lt (show 2 * vs.length < 256 by omega), regsOf_regsBytes _ hv]
    split_ifs with h1 h2
    · exfalso; omega
    · exact absurd (h2 hn1) (by omega)
    · rfl
  | readFileRecord subs =>
    obtain ⟨h7, h245, hsize, hf⟩ := hq
    have henc : encodeRequest (Spec.Request.readFileRecord subs).toWire =
        Wire.byte 20 :: Wire.byte (subs.flatMap readSubBytes).length ::
          subs.flatMap readSubBytes := rfl
    have hsz : readFileResponseSize subs ≤ 247 := hsize
    have hL := length_readSubBytes subs
    have hp := parseReadSubs_bytes subs hf
    rw [henc]
    generalize subs.flatMap readSubBytes = body at hL hp
    have hv : (Wire.byte body.length).val = body.length := byte_val_lt (by omega)
    unfold decodeRequestFields
    simp [maxPduLength, Wire.byte_val, hv, hp]
    have c1 : ¬ (252 ≤ body.length) := by omega
    have c2 : ¬ (7 ≤ body.length → 245 < body.length) := fun h => absurd (h (by omega)) (by omega)
    have c3 : ¬ (247 < readFileResponseSize subs) := by omega
    simp only [c1, c2, c3, ↓reduceIte]
    rfl
  | writeFileRecord subs =>
    obtain ⟨h9, h251, hf⟩ := hq
    have h251' : (subs.map writeSubSize).sum ≤ 251 := h251
    have h9' : 9 ≤ (subs.map writeSubSize).sum := h9
    clear h9 h251
    have henc : encodeRequest (Spec.Request.writeFileRecord subs).toWire =
        Wire.byte 21 :: Wire.byte (subs.flatMap writeSubBytes).length ::
          subs.flatMap writeSubBytes := rfl
    have hL := length_writeSubBytes subs
    have hlen : subs.length ≤ (subs.flatMap writeSubBytes).length := by
      rw [hL]
      clear hL henc h9' h251' hf
      induction subs with
      | nil => simp
      | cons s ss ih => simp only [List.length_cons, List.map_cons, List.sum_cons, writeSubSize]; omega
    have hwf : ∀ s ∈ subs, s.fileNumber < 65536 ∧ s.recordNumber < 65536 ∧
        s.data.length < 65536 ∧ ∀ v ∈ s.data, v < 65536 := by
      intro s hs
      obtain ⟨a, b, c⟩ := hf s hs
      refine ⟨a, b, ?_, c⟩
      have : writeSubSize s ≤ (subs.map writeSubSize).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hs)
      simp only [writeSubSize] at this
      omega
    have hp := parseWriteSubs_bytes _ _ hlen hwf
    rw [henc]
    generalize subs.flatMap writeSubBytes = body at hL hp hlen
    have hv : (Wire.byte body.length).val = body.length := byte_val_lt (by omega)
    unfold decodeRequestFields
    simp [maxPduLength, Wire.byte_val, hv, hp]
    have c1 : ¬ (252 ≤ body.length) := by omega
    have c2 : ¬ (9 ≤ body.length → 251 < body.length) := fun h => absurd (h (by omega)) (by omega)
    simp only [c1, c2, ↓reduceIte]
    rfl
  | maskWriteRegister a n o =>
    obtain ⟨ha, hn, ho⟩ := hq
    simp only [Spec.Request.toWire, encodeRequest, u16_eq, List.cons_append, List.nil_append]
    rw [show (0x16 : Byte) = Wire.byte 22 from rfl]
    unfold decodeRequestFields
    simp [maxPduLength, be16_bytes ha, be16_bytes hn, be16_bytes ho, Wire.byte_val]
  | readWriteMultipleRegisters rs rq ws vs =>
    obtain ⟨hrs, hrq1, hrq2, hws, hn1, hn2, hv⟩ := hq
    simp only [Spec.Request.toWire, encodeRequest, u16_eq, List.cons_append, List.nil_append]
    rw [show (0x17 : Byte) = Wire.byte 23 from rfl]
    unfold decodeRequestFields
    simp [maxPduLength, be16_bytes hrs, be16_bytes (show rq < 65536 by omega), be16_bytes hws,
      be16_bytes (show vs.length < 65536 by omega), Wire.byte_val,
      length_regsBytes, byte_val_lt (show 2 * vs.length < 256 by omega), regsOf_regsBytes _ hv]
    split_ifs with h1 h2 h3
    · exfalso; omega
    · exact absurd (h2 hrq1) (by omega)
    · exact absurd (h3 hn1) (by omega)
    · rfl
  | readFifoQueue a =>
    simp only [Spec.Request.FieldsValid] at hq
    simp only [Spec.Request.toWire, encodeRequest, u16_eq, List.cons_append, List.nil_append]
    rw [show (0x18 : Byte) = Wire.byte 24 from rfl]
    unfold decodeRequestFields
    simp [maxPduLength, be16_bytes hq, Wire.byte_val]
  | canopenGeneralReference d =>
    simp only [Spec.Request.FieldsValid] at hq
    simp only [Spec.Request.toWire, encodeRequest, List.cons_append, List.nil_append]
    rw [show (0x2B : Byte) = Wire.byte 43 from rfl, show (0x0D : Byte) = Wire.byte 13 from rfl]
    unfold decodeRequestFields
    simp [maxPduLength, Wire.byte_val]
    omega
  | readDeviceIdentification code o =>
    simp only [Spec.Request.FieldsValid] at hq
    simp only [Spec.Request.toWire, encodeRequest]
    rw [show (0x2B : Byte) = Wire.byte 43 from rfl, show (0x0E : Byte) = Wire.byte 14 from rfl]
    unfold decodeRequestFields
    cases code <;>
      simp [maxPduLength, Wire.byte_val, ReadDevIdCode.toNat, ReadDevIdCode.ofNat?,
        Nat.mod_eq_of_lt hq]
  | other fc d =>
    obtain ⟨hfc, hd⟩ := hq
    simp only [Spec.Request.toWire, encodeRequest]
    unfold decodeRequestFields
    have hl : (Wire.byte fc :: d).length ≤ maxPduLength := by
      simp only [List.length_cons, maxPduLength]; omega
    simp only [List.length_cons, maxPduLength] at hl
    have hcode : fc = 65 ∨ fc = 66 ∨ fc = 67 ∨ fc = 68 ∨ fc = 69 ∨ fc = 70 ∨ fc = 71 ∨
        fc = 72 ∨ fc = 100 ∨ fc = 101 ∨ fc = 102 ∨ fc = 103 ∨ fc = 104 ∨ fc = 105 ∨ fc = 106 ∨
        fc = 107 ∨ fc = 108 ∨ fc = 109 ∨ fc = 110 ∨ fc = 9 ∨ fc = 10 ∨ fc = 13 ∨ fc = 14 ∨
        fc = 41 ∨ fc = 42 ∨ fc = 90 ∨ fc = 91 ∨ fc = 125 ∨ fc = 126 ∨ fc = 127 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfc
      omega
    rcases hcode with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;>
      simp [Wire.byte_val, category, assignedPublicCodes, reservedCodes, maxPduLength]
    all_goals omega

/-- Every request in the engine's domain has an encoding ([APP] 4.1, 6). -/
theorem decodeRequest_encode (q : Spec.Request) (hq : q.Valid) :
    decodeRequest (encodeRequest q.toWire) = .ok q.toWire := by
  unfold decodeRequest
  rw [decodeRequestFields_encode q hq.1]
  simp [(Interface.staticAddressOk_toWire q).1 hq.2]

theorem encodes_request (q : Spec.Request) (hq : q.Valid) :
    EncodesRequest q.toWire (encodeRequest q.toWire) :=
  decodeRequest_encode q hq

/-- The canonical encoding's Write Multiple Coils padding is zero
([APP] 6.11). -/
theorem encodeRequest_padding (q : Spec.Request) (hq : q.Valid) :
    RequestPaddingZero (encodeRequest q.toWire) := by
  have hhead : (encodeRequest q.toWire).head? = some (Wire.byte q.functionCode) := by
    cases q <;> rfl
  have other : q.functionCode ≠ 15 → RequestPaddingZero (encodeRequest q.toWire) := by
    intro hne
    have hlt : q.functionCode < 256 := by
      have := hq.1
      cases q <;> simp_all [Spec.Request.functionCode, Spec.Request.FieldsValid]
      all_goals omega
    unfold RequestPaddingZero
    split
    · next fcb _ _ _ _ _ _ heq =>
      rw [heq] at hhead
      simp only [List.head?_cons, Option.some.injEq] at hhead
      rw [hhead, byte_val_lt hlt]
      intro h; exact absurd h hne
    · trivial
  cases q with
  | writeMultipleCoils a vs =>
    obtain ⟨ha, hn1, hn2⟩ := hq.1
    simp only [Spec.Request.toWire, encodeRequest, u16_eq, List.cons_append, List.nil_append,
      RequestPaddingZero]
    intro _
    rw [be16_bytes (show vs.length < 65536 by omega)]
    exact paddingZero_pack vs
  | other fc d =>
    apply other
    have h := hq.1.1
    simp only [Spec.Request.functionCode, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    omega
  | _ => exact other (by simp [Spec.Request.functionCode])

end Modbus.RoundTrip

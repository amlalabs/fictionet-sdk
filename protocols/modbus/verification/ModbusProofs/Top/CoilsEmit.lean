import ModbusProofs.Top.Rfc
import Modbus.Facts.RoundTrip

/-! # Write Multiple Coils, written ([APP] 6.11)

`encode_write_coils start quantity packed` writes the request that sets
`quantity` coils from `start` to the first `quantity` bits of `packed`, LSB
first. It writes the canonical encoding (`Modbus.encodeRequest`): the bits of
the last octet past the quantity are zero, as "Unused bits in the last data
byte should be zero-filled" ([APP] 6.11) asks, whatever `packed` holds there.
It refuses exactly the arguments that name no valid request or whose `packed`
is not the quantity's octet count. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning Wire

namespace ModbusCoilsEmit

/-! ## Bits of an octet -/

theorem bitOf_testBit (b : U8) (i : Nat) : Modbus.bitOf b i = b.val.testBit i := by
  unfold Modbus.bitOf
  rw [Nat.testBit_eq_decide_div_mod_eq]
  cases h : b.val / 2 ^ i % 2 == 1 <;> simp_all

theorem length_bitsOfByte (b : U8) : (Modbus.bitsOfByte b).length = 8 := by
  simp [Modbus.bitsOfByte]

/-- An octet is its bits. -/
theorem bitsOfByte_inj {a b : U8} (h : Modbus.bitsOfByte a = Modbus.bitsOfByte b) : a = b := by
  apply UScalar.eq_of_val_eq
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 8
  · have := congrArg (fun l => l[i]?) h
    simp only [Modbus.bitsOfByte, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.some.injEq, bitOf_testBit] at this
    exact this
  · have ha : a.val < 2 ^ i :=
      lt_of_lt_of_le a.hBounds (Nat.pow_le_pow_right (by norm_num) (by simp at hi ⊢; omega))
    have hb : b.val < 2 ^ i :=
      lt_of_lt_of_le b.hBounds (Nat.pow_le_pow_right (by norm_num) (by simp at hi ⊢; omega))
    rw [Nat.testBit_lt_two_pow ha, Nat.testBit_lt_two_pow hb]

/-- Octet strings are their bits. -/
theorem unpackBits_inj : ∀ {l m : List U8}, Modbus.unpackBits l = Modbus.unpackBits m → l = m
  | [], [], _ => rfl
  | [], b :: m, h => by
    have := congrArg List.length h
    simp [Modbus.RoundTrip.length_unpackBits] at this
  | a :: l, [], h => by
    have := congrArg List.length h
    simp [Modbus.RoundTrip.length_unpackBits] at this
  | a :: l, b :: m, h => by
    simp only [Modbus.unpackBits, List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [length_bitsOfByte, length_bitsOfByte])
    rw [bitsOfByte_inj h1, unpackBits_inj h2]

theorem unpackBits_append (l m : List U8) :
    Modbus.unpackBits (l ++ m) = Modbus.unpackBits l ++ Modbus.unpackBits m := by
  simp [Modbus.unpackBits, List.flatMap_append]

/-- The low `k` bits of an octet under the mask `2 ^ k - 1`, then zeros. -/
theorem bits_mask (b m : U8) (k : Nat) (hk : k ≤ 8) (hm : m.val = 2 ^ k - 1) :
    Modbus.bitsOfByte (b &&& m) =
      (Modbus.bitsOfByte b).take k ++ List.replicate (8 - k) false := by
  apply List.ext_getElem
  · simp [length_bitsOfByte]
    omega
  · intro i h1 h2
    rw [length_bitsOfByte] at h1
    simp only [Modbus.bitsOfByte, List.getElem_map, List.getElem_range, bitOf_testBit,
      UScalar.val_and, hm, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    rw [List.getElem_append]
    by_cases hi : i < k
    · simp [hi, bitOf_testBit, h1]
    · simp [hi]

/-! ## The packed values -/

/-- The octets `encode_write_coils` writes after the header: the packed
octets, the last one masked to the quantity's bits, are the canonical
packing of the first `quantity` bits. -/
theorem pack_masked (full : List U8) (last m : U8) (q : Nat)
    (hq : 8 * full.length < q) (hq8 : q ≤ 8 * full.length + 8)
    (hm : m.val = 2 ^ (q - 8 * full.length) - 1) :
    full ++ [last &&& m] = Modbus.packBits ((Modbus.unpackBits (full ++ [last])).take q) := by
  apply unpackBits_inj
  have hk : q - 8 * full.length ≤ 8 := by omega
  have hlen : (Modbus.unpackBits full).length = 8 * full.length :=
    Modbus.RoundTrip.length_unpackBits full
  have htake : (Modbus.unpackBits (full ++ [last])).take q =
      Modbus.unpackBits full ++ (Modbus.bitsOfByte last).take (q - 8 * full.length) := by
    rw [unpackBits_append, List.take_append, hlen, List.take_of_length_le (by omega)]
    simp [Modbus.unpackBits]
  rw [Modbus.RoundTrip.unpack_pack, htake, unpackBits_append]
  have hl : (Modbus.unpackBits full ++
      (Modbus.bitsOfByte last).take (q - 8 * full.length)).length = q := by
    rw [List.length_append, hlen, List.length_take, length_bitsOfByte]
    omega
  rw [hl, List.append_assoc]
  congr 1
  simp only [Modbus.unpackBits, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [bits_mask last m _ hk hm]
  congr 2
  simp only [Modbus.RoundTrip.pad, Modbus.ceil8]
  omega

/-- `coil_mask q` keeps the bits of the last packed octet that hold coils:
the low `q - 8 * (ceil8 q - 1)` of them. -/
theorem coil_mask_spec (q : U16) (hq : 1 ≤ q.val) :
    ∃ m, modbus.coil_mask q = ok m ∧
      m.val = 2 ^ (q.val - 8 * (Modbus.ceil8 q.val - 1)) - 1 := by
  unfold modbus.coil_mask
  have hr : q.val % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have hk : q.val - 8 * (Modbus.ceil8 q.val - 1) = if q.val % 8 = 0 then 8 else q.val % 8 := by
    simp only [Modbus.ceil8]
    split <;> omega
  obtain ⟨r, hr1, hr2⟩ := Library.ok_of_spec (U16.rem_spec q (y := 8#u16) (by decide))
  rw [hr1, bind_ok]
  have hrv : r.val = q.val % 8 := by simpa using hr2
  simp only [lift, bind_ok]
  have hcv : (UScalar.cast UScalarTy.Usize r).val = q.val % 8 := by simp [hrv]
  rw [Pz.arr_index _ _ (by rw [hcv]; simpa using hr)]
  refine ⟨_, rfl, ?_⟩
  rw [hcv, hk]
  generalize q.val % 8 = j at hr
  interval_cases j <;> simp [modbus.COIL_MASKS, Std.Array.make]

/-! ## The encoder -/

/-- The bytes `encode_write_coils` writes, when it writes. -/
theorem encode_write_coils_spec (start quantity : U16) (packed : Slice U8) :
    ∃ out, modbus.encode_write_coils start quantity packed = ok out ∧ match out with
      | none => ¬ ((Modbus.Request.writeMultipleCoils start.val
            ((Modbus.unpackBits packed.val).take quantity.val)).Valid ∧
          packed.val.length = Modbus.ceil8 quantity.val)
      | some e => ((Modbus.Request.writeMultipleCoils start.val
            ((Modbus.unpackBits packed.val).take quantity.val)).Valid ∧
          packed.val.length = Modbus.ceil8 quantity.val) ∧
        Writes (parse.Seq.Insts.Fictionet_codecEmitEmit
          (parse.Seq.Insts.Fictionet_codecEmitEmit
            (emit.PutArray.Insts.Fictionet_codecEmitEmit 6#usize)
            emit.PutBytes.Insts.Fictionet_codecEmitEmit)
          (emit.PutArray.Insts.Fictionet_codecEmitEmit 1#usize)) e
          (Modbus.encodeRequest (.writeMultipleCoils start.val
            ((Modbus.unpackBits packed.val).take quantity.val))) := by
  have hlenv : ∀ q : Nat, packed.val.length = Modbus.ceil8 q →
      ((Modbus.unpackBits packed.val).take q).length = q := by
    intro q h
    rw [List.length_take, Modbus.RoundTrip.length_unpackBits, h]
    simp only [Modbus.ceil8]
    omega
  have hvalid : ∀ q : Nat, packed.val.length = Modbus.ceil8 q →
      ((Modbus.Request.writeMultipleCoils start.val
        ((Modbus.unpackBits packed.val).take q)).Valid ↔
        (1 ≤ q ∧ q ≤ 1968 ∧ start.val + q ≤ 65536)) := by
    intro q h
    have := hlenv q h
    have hs := start.hBounds
    simp only [Modbus.Request.Valid, Modbus.Request.FieldsValid, Modbus.Request.staticAddressOk,
      this, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨_, h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by simpa using hs, h1, h2⟩, h3⟩
  unfold modbus.encode_write_coils
  by_cases h0 : quantity = 0#u16
  · refine ⟨none, by simp only [h0, ↓reduceIte], ?_⟩
    rintro ⟨hv, hl⟩
    have := (hvalid _ hl).1 hv
    have : quantity.val = 0 := by rw [h0]; rfl
    omega
  have h0' : quantity.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by simpa using h))
  simp only [h0, ↓reduceIte]
  by_cases hbig : quantity > 1968#u16
  · refine ⟨none, by simp only [hbig, ↓reduceIte], ?_⟩
    rintro ⟨hv, hl⟩
    have := (hvalid _ hl).1 hv
    have : 1968 < quantity.val := by scalar_tac
    omega
  have hbig' : quantity.val ≤ 1968 := by scalar_tac
  simp only [hbig, ↓reduceIte]
  simp only [lift, bind_ok]
  obtain ⟨sum, hsum, hsumv⟩ := Library.ok_of_spec (U32.add_spec
    (x := UScalar.cast UScalarTy.U32 start) (y := UScalar.cast UScalarTy.U32 quantity)
    (by scalar_tac))
  rw [hsum, bind_ok]
  have hsumv' : sum.val = start.val + quantity.val := by simpa using hsumv
  by_cases hover : sum > 65536#u32
  · refine ⟨none, by simp only [hover, ↓reduceIte], ?_⟩
    rintro ⟨hv, hl⟩
    have := (hvalid _ hl).1 hv
    have : 65536 < sum.val := by scalar_tac
    omega
  have hover' : start.val + quantity.val ≤ 65536 := by scalar_tac
  simp only [hover, ↓reduceIte]
  obtain ⟨count, hcount, hcountv⟩ := Library.ok_of_spec (UScalar.div_ceil.spec
    (UScalar.cast UScalarTy.Usize quantity) 8#usize (by simp))
  rw [show core.num.Usize.div_ceil (UScalar.cast UScalarTy.Usize quantity) 8#usize = ok count
    from hcount, bind_ok]
  have hc : count.val = Modbus.ceil8 quantity.val := by
    rw [hcountv, Nat.ceilDiv_eq_add_pred_div]
    simp [Modbus.ceil8]
  by_cases hne : (Slice.len packed != count) = true
  · refine ⟨none, by simp only [hne, ↓reduceIte], ?_⟩
    rintro ⟨-, hl⟩
    simp only [bne_iff_ne, ne_eq] at hne
    exact hne (UScalar.eq_of_val_eq (by simpa [hc] using hl))
  have hl : packed.val.length = Modbus.ceil8 quantity.val := by
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
    rw [← hc, ← hne]; rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have hc1 : 1 ≤ count.val := by rw [hc]; simp only [Modbus.ceil8]; omega
  obtain ⟨i5, hi5, hi5v⟩ := Library.ok_of_spec (Usize.sub_spec (x := count) (y := 1#usize)
    (by scalar_tac))
  rw [hi5, bind_ok, byte_at_spec]
  have hi5v' : i5.val = count.val - 1 := by simpa using hi5v.1
  have hlast : i5.val < packed.val.length := by rw [hl, ← hc]; omega
  rw [List.getElem?_eq_getElem hlast, bind_ok]
  have hle : i5.val ≤ packed.length := by
    have : packed.length = packed.val.length := rfl
    omega
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
    show i5 ≤ packed.length from hle, ↓reduceIte, bind_ok]
  obtain ⟨s1, s0, hs⟩ : ∃ s1 s0, (core.num.U16.to_be_bytes start).val = [s1, s0] := by
    rw [ModbusHeader.to_be_bytes_val]
    exact ⟨_, _, rfl⟩
  obtain ⟨q1, q0, hq⟩ : ∃ q1 q0, (core.num.U16.to_be_bytes quantity).val = [q1, q0] := by
    rw [ModbusHeader.to_be_bytes_val]
    exact ⟨_, _, rfl⟩
  simp only [Pz.arr_index _ _ (by decide : (0#usize).val < (2#usize).val),
    Pz.arr_index _ _ (by decide : (1#usize).val < (2#usize).val), hs, hq, bind_ok]
  obtain ⟨m, hm, hmv⟩ := coil_mask_spec quantity (by omega)
  simp only [emit.PutArray.new, emit.PutBytes.new, parse.Seq.new, hm, bind_ok]
  have hvq : 1 ≤ quantity.val ∧ quantity.val ≤ 1968 ∧ start.val + quantity.val ≤ 65536 :=
    ⟨by omega, hbig', hover'⟩
  refine ⟨_, rfl, ⟨(hvalid _ hl).2 hvq, hl⟩, ?_⟩
  -- The bytes: the six header octets, the full packed octets, the masked last one.
  let full : Slice U8 := Slice.from (packed.val.slice 0 i5.val) (by scalar_tac)
  have hfull : full.val = packed.val.take i5.val := by
    simp [full, List.slice]
  have hw1 := ModbusHeader.put_writes
    (Std.Array.make 6#usize [15#u8, s1, s0, q1, q0, UScalar.cast UScalarTy.U8 count])
    [15#u8, s1, s0, q1, q0, UScalar.cast UScalarTy.U8 count] rfl
  have hw2 := putBytes_writes full _ rfl
  have hw3 := ModbusHeader.put_writes (Std.Array.make 1#usize [packed.val[i5.val] &&& m])
    [packed.val[i5.val] &&& m] rfl
  have hw := seq_writes _ _ (seq_writes _ _ hw1 hw2 _ rfl) hw3 _ rfl
  have e0 : [s1, s0][(0#usize).val]! = s1 := rfl
  have e1 : [s1, s0][(1#usize).val]! = s0 := rfl
  have e2 : [q1, q0][(0#usize).val]! = q1 := rfl
  have e3 : [q1, q0][(1#usize).val]! = q0 := rfl
  simp only [e0, e1, e2, e3]
  convert hw using 1
  -- `encodeRequest` writes the same octets.
  have hq' := hlenv _ hl
  have hpacked : packed.val = full.val ++ [packed.val[i5.val]] := by
    rw [hfull, ← List.take_succ_eq_append_getElem hlast]
    rw [List.take_of_length_le (by omega)]
  have hfl : full.val.length = Modbus.ceil8 quantity.val - 1 := by
    rw [hfull, List.length_take]
    omega
  have hpack : Modbus.packBits ((Modbus.unpackBits packed.val).take quantity.val) =
      full.val ++ [packed.val[i5.val] &&& m] := by
    conv_lhs => rw [hpacked]
    refine (pack_masked full.val _ m quantity.val ?_ ?_ ?_).symm
    · rw [hfl]; simp only [Modbus.ceil8]; omega
    · rw [hfl]; simp only [Modbus.ceil8]; omega
    · rw [hfl]; exact hmv
  have hc8 : UScalar.cast UScalarTy.U8 count = byte (Modbus.ceil8 quantity.val) := by
    apply UScalar.eq_of_val_eq
    rw [byte_val]
    simp [hc]
  have hsb : [s1, s0] = Modbus.u16 start.val := by
    rw [← hs, ModbusHeader.to_be_bytes_val]
  have hqb : [q1, q0] = Modbus.u16 quantity.val := by
    rw [← hq, ModbusHeader.to_be_bytes_val]
  simp only [Modbus.encodeRequest, hq', hpack, hc8, ← hsb, ← hqb]
  simp
  rfl

/-- The Write Multiple Coils encoder (15) against the request decoder of
[APP] 6.11. It refuses exactly the arguments that name no valid request or
whose packed octets are not the quantity's count. Otherwise it writes, in
one call with room for them, the canonical encoding of the request: bytes
the decoder reads back as that request (`EncodesRequest`) whose unused bits
in the last data octet are zero (`RequestPaddingZero`), "Unused bits in the
last data byte should be zero-filled". -/
theorem encode_write_coils_rfc (start quantity : U16) (packed : Slice U8) :
    ∃ out, modbus.encode_write_coils start quantity packed = ok out ∧ match out with
      | none => ¬ ((Modbus.Request.writeMultipleCoils start.val
            ((Modbus.unpackBits packed.val).take quantity.val)).Valid ∧
          packed.val.length = Modbus.ceil8 quantity.val)
      | some e => ((Modbus.Request.writeMultipleCoils start.val
            ((Modbus.unpackBits packed.val).take quantity.val)).Valid ∧
          packed.val.length = Modbus.ceil8 quantity.val) ∧
        Modbus.EncodesRequest (.writeMultipleCoils start.val
            ((Modbus.unpackBits packed.val).take quantity.val))
          (Modbus.encodeRequest (.writeMultipleCoils start.val
            ((Modbus.unpackBits packed.val).take quantity.val))) ∧
        Modbus.RequestPaddingZero (Modbus.encodeRequest (.writeMultipleCoils start.val
            ((Modbus.unpackBits packed.val).take quantity.val))) ∧
        ∀ room : Slice U8, (Modbus.encodeRequest (.writeMultipleCoils start.val
            ((Modbus.unpackBits packed.val).take quantity.val))).length ≤ room.length →
          ∃ (n : Usize) (e' : parse.Seq (parse.Seq (emit.PutArray 6#usize) emit.PutBytes)
              (emit.PutArray 1#usize)) (room' : Slice U8),
            (parse.Seq.Insts.Fictionet_codecEmitEmit
              (parse.Seq.Insts.Fictionet_codecEmitEmit
                (emit.PutArray.Insts.Fictionet_codecEmitEmit 6#usize)
                emit.PutBytes.Insts.Fictionet_codecEmitEmit)
              (emit.PutArray.Insts.Fictionet_codecEmitEmit 1#usize)).emit e room =
              ok ((n, true), e', room') ∧
            room'.val = Modbus.encodeRequest (.writeMultipleCoils start.val
                ((Modbus.unpackBits packed.val).take quantity.val)) ++
              room.val.drop (Modbus.encodeRequest (.writeMultipleCoils start.val
                ((Modbus.unpackBits packed.val).take quantity.val))).length := by
  obtain ⟨out, ho, h⟩ := encode_write_coils_spec start quantity packed
  refine ⟨out, ho, ?_⟩
  cases out with
  | none => exact h
  | some e =>
    obtain ⟨hv, hw⟩ := h
    exact ⟨hv, Modbus.RoundTrip.encodes_request _ hv.1,
      Modbus.RoundTrip.encodeRequest_padding _ hv.1, ModbusRfc.one_room hw⟩

#print axioms encode_write_coils_spec
#print axioms encode_write_coils_rfc

end ModbusCoilsEmit

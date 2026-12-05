import ModbusProofs.Top.Rfc
import ModbusProofs.Effect.CoilsEmit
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
  have hk : q.val - 8 * (Modbus.ceil8 q.val - 1) = if q.val % 8 = 0 then 8 else q.val % 8 := by
    simp only [Modbus.ceil8]
    split <;> omega
  obtain ⟨m, hm, hmv⟩ := ModbusEffect.coil_mask_effect q
  exact ⟨m, hm, by rw [hk]; exact hmv⟩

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
  obtain ⟨out, ho, heff⟩ := ModbusEffect.encode_write_coils_effect start quantity packed
  refine ⟨out, ho, ?_⟩
  cases out with
  | none =>
    rintro ⟨hv, hl⟩
    have hvals := (hvalid _ hl).1 hv
    exact heff ⟨hvals.1, hvals.2.1, hvals.2.2, by simpa [Modbus.ceil8] using hl⟩
  | some e =>
    have hplen : packed.val.length = Modbus.ceil8 quantity.val := by
      simpa [Modbus.ceil8] using heff.packed_len
    have hvq : 1 ≤ quantity.val ∧ quantity.val ≤ 1968 ∧ start.val + quantity.val ≤ 65536 :=
      ⟨heff.quantity_pos, heff.quantity_le, heff.span_ok⟩
    refine ⟨⟨(hvalid _ hplen).2 hvq, hplen⟩, ?_⟩
    obtain ⟨m, hmv, hw⟩ := heff.writes
    have hq' := hlenv _ hplen
    have hlast : (quantity.val + 7) / 8 - 1 < packed.val.length := by
      rw [heff.packed_len]; omega
    have hpacked : packed.val = packed.val.take ((quantity.val + 7) / 8 - 1) ++
        [packed.val[(quantity.val + 7) / 8 - 1]!] := by
      rw [getElem!_pos packed.val _ hlast, ← List.take_succ_eq_append_getElem hlast]
      rw [List.take_of_length_le (by rw [heff.packed_len]; omega)]
    have hfl : (packed.val.take ((quantity.val + 7) / 8 - 1)).length =
        Modbus.ceil8 quantity.val - 1 := by
      rw [List.length_take, heff.packed_len]
      simp only [Modbus.ceil8]
      omega
    have hk : quantity.val - 8 * (Modbus.ceil8 quantity.val - 1) =
        if quantity.val % 8 = 0 then 8 else quantity.val % 8 := by
      simp only [Modbus.ceil8]
      split <;> omega
    have hpack : Modbus.packBits ((Modbus.unpackBits packed.val).take quantity.val) =
        packed.val.take ((quantity.val + 7) / 8 - 1) ++
          [packed.val[(quantity.val + 7) / 8 - 1]! &&& m] := by
      conv_lhs => rw [hpacked]
      refine (pack_masked (packed.val.take ((quantity.val + 7) / 8 - 1)) _ m quantity.val
        ?_ ?_ ?_).symm
      · rw [hfl]; simp only [Modbus.ceil8]; omega
      · rw [hfl]; simp only [Modbus.ceil8]; omega
      · rw [hfl, hk]; exact hmv
    unfold ModbusEffect.coilsEmitter at hw
    convert hw using 1
    simp only [Modbus.encodeRequest, Modbus.u16, Modbus.ceil8, hq', hpack]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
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

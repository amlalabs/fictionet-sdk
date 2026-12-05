import ModbusProofs.Effect.Constants

/-! # Effect lemmas for the MBAP header

Field-level specifications for `Header::ofBytes`, `Header::read_from_prefix`,
`Header::new`, and `Header::bytes`, without constructing native record
literals. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_modbus Wire CodecMeaning

namespace ModbusEffect

/-- The number a big-endian 16-bit field holds. -/
abbrev word16 (x : fictionet_pz.byteorder.U16) : Std.U16 := core.num.U16.from_be_bytes x

/-- The big-endian 16-bit field at octet `k`, as its octets. -/
def arr2 (l : List U8) (k : Nat) : fictionet_pz.byteorder.U16 :=
  Std.Array.make 2#usize [l[k]!, l[k + 1]!]

/-- The big-endian 16-bit field at octet `k`, as a number. -/
def field16 (l : Bytes) (k : Nat) : U16 := uintOf .U16 (beNat ((l.drop k).take 2))

/-- The four fields of a decoded or constructed MBAP header. -/
structure HeaderFields (h : modbus.Header)
    (t p l : fictionet_pz.byteorder.U16) (u : U8) : Prop where
  transaction : h.transaction = t
  protocol : h.protocol = p
  length : h.length = l
  unit : h.unit = u

/-- The header parsed from the first 7 octets of `l`. -/
def headerValue (l : List U8) : modbus.Header :=
  modbus.Header.ofBytes
    (Std.Array.make 7#usize [l[0]!, l[1]!, l[2]!, l[3]!, l[4]!, l[5]!, l[6]!])

theorem headerValue_fields (l : List U8) :
    HeaderFields (headerValue l) (arr2 l 0) (arr2 l 2) (arr2 l 4) l[6]! := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [headerValue, modbus.Header.ofBytes, arr2]

theorem header_ofBytes_headOf (s : Slice U8) (h : ¬ s.length < (7#usize).val) :
    modbus.Header.ofBytes (Pz.headOf 7#usize s h) = headerValue s.val := by
  simp [headerValue, modbus.Header.ofBytes, Pz.headOf_val]

theorem header_read_effect (s : Slice U8) :
    modbus.Header.Insts.Fictionet_pzFromBytes.read_from_prefix s =
      ok (if s.val.length < 7 then .Err () else .Ok (headerValue s.val, s.drop 7#usize)) := by
  rw [modbus.Header.read_from_prefix_eq]
  unfold Pz.readOf
  by_cases h7 : s.val.length < 7
  · simp [h7]
  · have h7' : ¬ s.length < (7#usize).val := by simpa [Slice.length] using h7
    simp only [h7', ↓reduceDIte, h7, ↓reduceIte, header_ofBytes_headOf]

theorem to_be_bytes_val (x : Std.U16) : (core.num.U16.to_be_bytes x).val = beBytes 2 x.val := by
  have hw : (word16 (core.num.U16.to_be_bytes x)).val = beNat (core.num.U16.to_be_bytes x).val := by
    have hl := (core.num.U16.to_be_bytes x).property
    match h : (core.num.U16.to_be_bytes x).val, hl with
    | [a, b], _ =>
      have hx : core.num.U16.to_be_bytes x = Std.Array.make 2#usize [a, b] :=
        Std.Array.ext _ _ (by simp [h])
      rw [hx, Pz.be16_val]
      simp [beNat]
  simp only [word16, Pz.be16_from_to] at hw
  rw [hw]
  have hb := beBytes_beNat (core.num.U16.to_be_bytes x).val
  have h2 : (core.num.U16.to_be_bytes x).val.length = 2 := by simp
  rw [h2] at hb
  exact hb.symm

/-- Result of `Header::new t p l u`. -/
structure HeaderNewPost (t p l : Std.U16) (u : U8) (h : modbus.Header) : Prop where
  run : modbus.Header.new t p l u = ok h
  fields : HeaderFields h
    (core.num.U16.to_be_bytes t) (core.num.U16.to_be_bytes p) (core.num.U16.to_be_bytes l) u
  bytes : modbus.Header.bytes h =
    beBytes 2 t.val ++ (beBytes 2 p.val ++ (beBytes 2 l.val ++ [u]))

theorem header_new_effect (t p l : Std.U16) (u : U8) :
    ∃ h, HeaderNewPost t p l u h := by
  have h : ∃ h, modbus.Header.new t p l u = ok h ∧
      HeaderFields h (core.num.U16.to_be_bytes t) (core.num.U16.to_be_bytes p)
        (core.num.U16.to_be_bytes l) u ∧
      modbus.Header.bytes h =
        beBytes 2 t.val ++ (beBytes 2 p.val ++ (beBytes 2 l.val ++ [u])) := by
    simp only [modbus.Header.new, Pz.u16_new, bind_ok]
    exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl⟩, by simp only [modbus.Header.bytes, to_be_bytes_val]⟩
  obtain ⟨hd, hrun, hfields, hbytes⟩ := h
  exact ⟨hd, { run := hrun, fields := hfields, bytes := hbytes }⟩

theorem header_bytes_eq (h : modbus.Header) :
    modbus.Header.bytes h =
      h.transaction.val ++ (h.protocol.val ++ (h.length.val ++ [h.unit])) := by
  simp only [modbus.Header.bytes]

end ModbusEffect

import FictionetProtoUdpPz
import ProtoUdp.Effect.HeaderNew
import PzBe
import Udp.Facts.ProtoSpec

/-! # The UDP header

The header is a `fictionet-pz` struct (`crates/protocols/udp/src/udp.rs`): four
big-endian 16-bit fields and the check `length >= 8`. The derive's theorems
(`FictionetProtoUdpPz`, generated) say what `pz_read`, `validate`, `parse`
and `pz_write` compute; this file joins them to the wire spec (RFC 768,
Format and Fields): `parse` is the spec's `decodeHeader`, and `pz_write`
gives the spec's `headerBytes` (`header_done`). -/

open Aeneas Aeneas.Std Result fictionet_proto_udp

namespace UdpHeader

/-- The number a big-endian 16-bit field holds. -/
local notation "num " x => core.num.U16.from_be_bytes x

/-- The big-endian 16-bit field at octet `k`. -/
def field16 (l : List U8) (k : Nat) : Std.U16 :=
  core.num.U16.from_be_bytes (Std.Array.make 2#usize [l[k]!, l[k + 1]!])

/-- The header in the first 8 octets: four big-endian 16-bit fields. -/
def headerValue (l : List U8) : udp.Header :=
  udp.Header.ofBytes (Std.Array.make 8#usize
    [l[0]!, l[1]!, l[2]!, l[3]!, l[4]!, l[5]!, l[6]!, l[7]!])

theorem source_num (l : List U8) : (num (headerValue l).source) = field16 l 0 := by
  unfold headerValue field16
  rw [ProtoUdpEffect.header_ofBytes_source]
  rfl

theorem destination_num (l : List U8) : (num (headerValue l).destination) = field16 l 2 := by
  unfold headerValue field16
  rw [ProtoUdpEffect.header_ofBytes_destination]
  rfl

theorem length_num (l : List U8) : (num (headerValue l).length) = field16 l 4 := by
  unfold headerValue field16
  rw [ProtoUdpEffect.header_ofBytes_length]
  rfl

theorem checksum_num (l : List U8) : (num (headerValue l).checksum) = field16 l 6 := by
  unfold headerValue field16
  rw [ProtoUdpEffect.header_ofBytes_checksum]
  rfl

/-- A 16-bit field's number is its two octets read big-endian. -/
theorem num_val (x : fictionet_pz.byteorder.U16) : (num x).val = Wire.beNat x.val := by
  have hl := x.property
  match h : x.val, hl with
  | [a, b], _ =>
    have hx : x = Std.Array.make 2#usize [a, b] := Std.Array.ext _ _ (by simp [h])
    rw [hx, Pz.be16_val]
    simp [Wire.beNat]

theorem field16_val (l : List U8) (k : Nat) (h : k + 2 ≤ l.length) :
    (field16 l k).val = Wire.beNat ((l.drop k).take 2) := by
  unfold field16
  rw [Pz.be16_val]
  obtain ⟨xs, ys, rfl, hxs⟩ : ∃ xs ys, l = xs ++ ys ∧ xs.length = k :=
    ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, by simp; omega⟩
  match ys, h with
  | a :: b :: rest, _ => simp [Wire.beNat, hxs]
  | [], h => simp at h; omega
  | [_], h => simp at h; omega

/-- The first octets of a slice are the slice's. -/
theorem ofBytes_headOf (s : Slice U8) (h : ¬ s.length < (8#usize).val) :
    udp.Header.ofBytes (Pz.headOf 8#usize s h) = headerValue s.val := by
  unfold headerValue
  apply ProtoUdpEffect.header_ofBytes_eq_of_val
  intro k hk
  rw [Pz.headOf_val]
  have hk8 : k < 8 := hk
  match k, hk8 with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp [List.getElem!_eq_getElem?_getD]

/-- `parse` on every slice: `Short` below 8 octets, `Length` for a Length
below 8, else the four fields and the octets after them. -/
theorem parse_ok (s : Slice U8) :
    udp.Header.parse s = ok (
      if s.val.length < 8 then .Err .Short
      else if (field16 s.val 4).val < 8 then .Err .Length
      else .Ok (headerValue s.val, s.drop 8#usize)) := by
  rw [udp.Header.parse_eq]
  unfold Pz.parseOf
  by_cases h8 : s.val.length < 8
  · have : s.length < (8#usize).val := by simpa [Slice.length] using h8
    simp [h8]
  · have h8' : ¬ s.length < (8#usize).val := by simpa [Slice.length] using h8
    simp only [h8', ↓reduceDIte, h8, ↓reduceIte, ofBytes_headOf]
    rw [ProtoUdpEffect.header_check_eq]
    simp only [length_num]
    by_cases hl : (field16 s.val 4).val < 8
    · have : field16 s.val 4 < 8#u16 := by scalar_tac
      simp [this, hl]
    · have : ¬ field16 s.val 4 < 8#u16 := by scalar_tac
      simp [this, hl]

/-! ## The wire spec -/

/-- The spec's octet for a translated byte. -/
def oct (b : U8) : UInt8 := ⟨b.bv⟩

theorem beNat_two (x y : U8) : Wire.beNat [x, y] = Udp.be16 (oct x) (oct y) := rfl

/-- The header's fields as the spec's `Udp.Header` (RFC 768, Format). -/
def specHeader (h : udp.Header) : Udp.Header :=
  { srcPort := (num h.source).val, dstPort := (num h.destination).val,
    length := (num h.length).val, checksum := (num h.checksum).val }

/-- The spec's rejection for each refusal of `parse`. -/
def errOf : udp.Error → Udp.RecvError
  | .Short => .truncatedHeader
  | .Length => .lengthBelowMinimum

/-- The spec's `decodeHeader` on the octets of a slice. -/
theorem decode_spec (l : List U8) :
    Udp.decodeHeader (l.map oct) =
      if l.length < 8 then .error .truncatedHeader
      else if (field16 l 4).val < 8 then .error .lengthBelowMinimum
      else .ok (specHeader (headerValue l)) := by
  by_cases h8 : l.length < 8
  · have : Udp.parseHeader (l.map oct) = none := by
      match l, h8 with
      | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | [_, _, _, _], _ | [_, _, _, _, _], _
      | [_, _, _, _, _, _], _ | [_, _, _, _, _, _, _], _ => rfl
    simp [Udp.decodeHeader, this, h8]
  · match l, h8 with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, _ =>
      have v : ∀ k, k + 2 ≤ 8 → (field16 (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) k).val =
          Wire.beNat (((b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest).drop k).take 2) :=
        fun k h => field16_val _ k (by simp; omega)
      simp only [Udp.decodeHeader, List.map_cons, Udp.parseHeader, specHeader, source_num,
        destination_num, length_num, checksum_num, v 0 (by omega), v 2 (by omega), v 4 (by omega),
        v 6 (by omega), List.length_cons, Udp.headerLen]
      have hr : ¬ rest.length + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 < 8 := by omega
      simp only [hr, ↓reduceIte]
      split_ifs <;> rfl
    | [], h | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h | [_, _, _, _, _], h
    | [_, _, _, _, _, _], h | [_, _, _, _, _, _, _], h => simp at h

/-- A 16-bit field's octets are the spec's `beBytes 2` of its number. -/
theorem field_bytes (x : fictionet_pz.byteorder.U16) : x.val.map oct = Udp.beBytes 2 (num x).val := by
  rw [num_val, Udp.beBytes]
  have := Wire.beBytes_beNat x.val
  have h2 : x.val.length = 2 := by simp
  rw [h2] at this
  rw [this]
  rfl

/-- A number's two big-endian octets are `Wire.beBytes 2` of it. -/
theorem to_be_bytes_val (x : Std.U16) : (core.num.U16.to_be_bytes x).val = Wire.beBytes 2 x.val := by
  have h := num_val (core.num.U16.to_be_bytes x)
  rw [Pz.be16_from_to] at h
  rw [h]
  have := Wire.beBytes_beNat (core.num.U16.to_be_bytes x).val
  have h2 : (core.num.U16.to_be_bytes x).val.length = 2 := by simp
  rw [h2] at this
  exact this.symm

/-- `Header::new`: the four numbers in network order. -/
theorem new_eq (a b c d : Std.U16) :
    udp.Header.new a b c d = ok (ProtoUdpEffect.headerNewValue a b c d) :=
  ProtoUdpEffect.header_new_eq a b c d

/-- The header's rules met by the Rust: `parse` is the spec's `decodeHeader`
on every slice, its refusals the spec's rejections, and the rest after the
8 octets is the data; `pz_write` writes the spec's `headerBytes` of every
header (RFC 768 Format and Fields). -/
theorem header_done :
    (∀ s : Slice U8, ∃ r, udp.Header.parse s = ok r ∧
      match r with
      | .Ok (h, rest) => Udp.decodeHeader (s.val.map oct) = .ok (specHeader h) ∧
          rest.val = s.val.drop 8
      | .Err e => Udp.decodeHeader (s.val.map oct) = .error (errOf e)) ∧
    (∀ h : udp.Header, ∃ a, udp.Header.pz_write h = ok a ∧
      a.val.map oct = Udp.headerBytes (specHeader h)) := by
  refine ⟨fun s => ⟨_, parse_ok s, ?_⟩, fun h => ⟨_, udp.Header.pz_write_eq h, ?_⟩⟩
  · rw [decode_spec]
    by_cases h8 : s.val.length < 8
    · simp [h8, errOf]
    · by_cases hl : (field16 s.val 4).val < 8
      · simp [h8, hl, errOf]
      · simp [h8, hl, Slice.drop]
  · simp only [udp.Header.toBytes_val, ProtoUdpEffect.header_bytes_eq, List.map_append, field_bytes,
      Udp.headerBytes, specHeader, List.append_assoc]

/-- Named result of `udp.Header.parse` against `Udp.decodeHeader`. -/
structure ParseOut (s : Slice U8) where
  res : core.result.Result (udp.Header × Slice U8) udp.Error
  spec : match res with
    | .Ok (h, rest) =>
        Udp.decodeHeader (s.val.map fun b : U8 => (⟨b.bv⟩ : UInt8)) =
          .ok (Udp.Header.mk (num h.source).val (num h.destination).val
            (num h.length).val (num h.checksum).val) ∧
        rest.val = s.val.drop Udp.headerLen
    | .Err e =>
        Udp.decodeHeader (s.val.map fun b : U8 => (⟨b.bv⟩ : UInt8)) =
          .error (match e with | .Short => .truncatedHeader | .Length => .lengthBelowMinimum)
  call : udp.Header.parse s = ok res

theorem parse_out (s : Slice U8) : Nonempty (ParseOut s) := by
  refine ⟨{
    res := if s.val.length < 8 then .Err .Short
      else if (field16 s.val 4).val < 8 then .Err .Length
      else .Ok (headerValue s.val, s.drop 8#usize)
    call := parse_ok s
    spec := by
      have hd := decode_spec s.val
      change Udp.decodeHeader (s.val.map fun b : U8 => (⟨b.bv⟩ : UInt8)) = _ at hd
      rw [hd]
      by_cases h8 : s.val.length < 8
      · simp [h8]
      · by_cases hl : (field16 s.val 4).val < 8
        · simp [h8, hl]
        · simp [h8, hl, Slice.drop, Udp.headerLen, specHeader]
  }⟩

end UdpHeader

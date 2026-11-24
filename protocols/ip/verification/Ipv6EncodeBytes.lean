import Ipv6EncodeDefs
import Ipv6Write

/-! # Octets for the writing half of `ipv6::encode`

Helpers for `Ipv6EncodeWrite`: an overwrite over any list (`ovw`, the
`Ipv4Write.wr` of octets, generalised to the `UInt8` octets the spec reads),
the length of a header's octets, the octets of a Fragment header, and what
the spec's `Shaped` says about the octets a layout takes. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip
open Ipv6EncodeDefs

set_option autoImplicit false

namespace Ipv6EncodeBytes

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-- The list `l` with `w` written over the entries from `a` on. -/
def ovw {α : Type} (l : List α) (a : Nat) (w : List α) : List α :=
  l.take a ++ w ++ l.drop (a + w.length)

theorem ovw_length {α : Type} (l w : List α) (a : Nat) (h : a + w.length ≤ l.length) :
    (ovw l a w).length = l.length := by
  simp only [ovw, List.length_append, List.length_take, List.length_drop]
  omega

theorem ovw_ovw {α : Type} (l w1 w2 : List α) (a : Nat)
    (h : a + w1.length + w2.length ≤ l.length) :
    ovw (ovw l a w1) (a + w1.length) w2 = ovw l a (w1 ++ w2) := by
  unfold ovw
  have h1 : (l.take a).length = a := by simp; omega
  rw [List.take_append, List.take_append]
  simp [h1, List.drop_append, List.take_drop, List.drop_drop]
  have e1 : List.take (a + w1.length) (List.take a l) = List.take a l := by
    rw [List.take_take]; congr 1; omega
  have e2 : List.drop (a + w1.length + w2.length) (List.take a l) = [] :=
    List.drop_eq_nil_of_le (by simp; omega)
  have e3 : List.drop (a + w1.length + w2.length - a) w1 = [] := List.drop_eq_nil_of_le (by omega)
  have e4 : a + w1.length + (a + w1.length + w2.length - a - w1.length) =
      a + (w1.length + w2.length) := by
    omega
  rw [e1, e2, e3, e4]
  simp

theorem slen {α : Type} (v : Slice α) : v.length = v.val.length := rfl

/-- A `U8` as the spec's octet. -/
theorem wire_ofNat (x : U8) : UInt8.ofBitVec (UScalar.bv x) = UInt8.ofNat x.val := by
  have h : (UInt8.ofBitVec (UScalar.bv x)).toNat = x.val := rfl
  rw [← h, UInt8.ofNat_toNat]

/-- A `U8` that holds `n` mod 256 is the spec's octet for `n`. -/
theorem u8_toNat (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := UInt8.toNat_ofNat'

theorem wire_u8 (x : U8) (n : Nat) (h : x.val = n % 256) :
    UInt8.ofBitVec (UScalar.bv x) = UInt8.ofNat n := by
  rw [wire_ofNat, h]
  exact UInt8.ofNat_mod_size

/-- Writing `w` into a slice and then reading it as the spec does. -/
theorem wire_wr (l w : List U8) (a : Nat) :
    (wire (Ipv4Write.wr l a w)) = ovw (wire l) a (wire w) := by
  simp [Ipv4Write.wr, ovw, List.map_append, List.map_take, List.map_drop, List.length_map]

theorem natBytes_length (n x : Nat) : (natBytes n x).length = n := by
  simp [natBytes]

theorem natBytes2_eq (v : Nat) :
    natBytes 2 v = [UInt8.ofNat (v / 256 % 256), UInt8.ofNat (v % 256)] := by
  simp [natBytes, List.range_succ]

theorem natBytes4_eq (v : Nat) :
    natBytes 4 v = [UInt8.ofNat (v / 16777216 % 256), UInt8.ofNat (v / 65536 % 256),
      UInt8.ofNat (v / 256 % 256), UInt8.ofNat (v % 256)] := by
  simp [natBytes, List.range_succ]

/-- Eight octets are the list of their values, when the spec reads each. -/
theorem list8_eq (L : Bytes) (hL : L.length = 8) (y0 y1 y2 y3 y4 y5 y6 y7 : UInt8)
    (h0 : byteAt L 0 = y0.toNat) (h1 : byteAt L 1 = y1.toNat) (h2 : byteAt L 2 = y2.toNat)
    (h3 : byteAt L 3 = y3.toNat) (h4 : byteAt L 4 = y4.toNat) (h5 : byteAt L 5 = y5.toNat)
    (h6 : byteAt L 6 = y6.toNat) (h7 : byteAt L 7 = y7.toNat) :
    L = [y0, y1, y2, y3, y4, y5, y6, y7] := by
  have key : ∀ (k : Nat) (y : UInt8), k < L.length → byteAt L k = y.toNat → L[k]? = some y := by
    intro k y hk h
    rw [List.getElem?_eq_getElem hk]
    congr 1
    apply UInt8.toNat_inj.mp
    simpa [byteAt, List.getElem?_eq_getElem hk] using h
  apply List.ext_getElem?
  intro k
  by_cases hk : k < 8
  · have hkL : k < L.length := by omega
    interval_cases k
    · exact key 0 y0 hkL h0
    · exact key 1 y1 hkL h1
    · exact key 2 y2 hkL h2
    · exact key 3 y3 hkL h3
    · exact key 4 y4 hkL h4
    · exact key 5 y5 hkL h5
    · exact key 6 y6 hkL h6
    · exact key 7 y7 hkL h7
  · have hLk : L.length ≤ k := by omega
    have hR : [y0, y1, y2, y3, y4, y5, y6, y7].length ≤ k := by simp; omega
    rw [List.getElem?_eq_none hLk, List.getElem?_eq_none hR]

/-- What `ipv6::fragment_octets` writes, as the spec reads the octets of a
Fragment header: the Next Header, a zero, the Fragment Offset and M flag
(`natBytes 2`), and the Identification (`natBytes 4`). -/
theorem fragment_octets_eq (f : ipv6.Fragment) (hoff : f.offset.val < 8192) :
    ipv6.fragment_octets f ⦃ a =>
      (wire a.val) = [UInt8.ofNat f.next_header.val, 0] ++
        natBytes 2 (8 * f.offset.val + if f.more then 1 else 0) ++
        natBytes 4 f.identification.val ⦄ := by
  apply WP.spec_mono (Ipv6Write.ipv6_fragment_write f)
  rintro a ⟨hlen, h0, h1, h2, h3, h4, h5⟩
  have hoff' : f.offset.val % 8192 = f.offset.val := Nat.mod_eq_of_lt hoff
  rw [hoff'] at h2
  have il : f.identification.val < 2 ^ 32 := by
    have := f.identification.hBounds; simpa using this
  have hw : be16 (wire a.val) 2 = 8 * f.offset.val + (if f.more = true then 1 else 0) := by
    have h3' : (be16 (wire a.val) 2 % 2 = 1) ↔ f.more = true := by
      rw [← h3]; simp
    split_ifs with hfm
    · have := h3'.mpr hfm
      omega
    · have : ¬ (be16 (wire a.val) 2 % 2 = 1) := fun hx => hfm (h3'.mp hx)
      omega
  generalize hmv : (if f.more then 1 else 0) = m at hw ⊢
  have hm1 : m ≤ 1 := by rw [← hmv]; split_ifs <;> norm_num
  have e16 : be16 (wire a.val) 2 = byteAt (wire a.val) 2 * 256 + byteAt (wire a.val) 3 :=
    Ipv6Write.be16_eq _ 2
  have e32 : be32 (wire a.val) 4 =
      ((byteAt (wire a.val) 4 * 256 + byteAt (wire a.val) 5) * 256 + byteAt (wire a.val) 6) * 256 +
        byteAt (wire a.val) 7 :=
    Ipv6Write.be32_eq _ 4
  have l2 := Ipv6Write.byteAt_lt (wire a.val) 2
  have l3 := Ipv6Write.byteAt_lt (wire a.val) 3
  have l4 := Ipv6Write.byteAt_lt (wire a.val) 4
  have l5 := Ipv6Write.byteAt_lt (wire a.val) 5
  have l6 := Ipv6Write.byteAt_lt (wire a.val) 6
  have l7 := Ipv6Write.byteAt_lt (wire a.val) 7
  rw [natBytes2_eq, natBytes4_eq]
  simp only [List.cons_append, List.nil_append]
  apply list8_eq
  · simp
  · rw [h0, u8_toNat]
    exact (Nat.mod_eq_of_lt (Ipv6Write.bits_lt _)).symm
  · rw [h1]; rfl
  all_goals (rw [u8_toNat]; omega)

/-- A header's fields and data fill `fixedOf h` octets and then `d`. -/
theorem headerOctets_length (h : ip.Extension) (d : Bytes) (hs : Shaped h d) :
    (headerOctets h d).length = fixedOf h + d.length := by
  cases h with
  | HopByHop nh s =>
    simp only [headerOctets, fixedOf, List.length_append, List.length_cons, List.length_nil]
  | DestinationOptions nh s =>
    simp only [headerOctets, fixedOf, List.length_append, List.length_cons, List.length_nil]
  | Routing nh rt sl s =>
    simp only [headerOctets, fixedOf, List.length_append, List.length_cons, List.length_nil]
  | Fragment nh o m i =>
    obtain ⟨-, rfl⟩ := hs
    simp [headerOctets, fixedOf, natBytes_length]
  | Authentication nh a b s => exact hs.elim

/-- The fixed octets of a laid-out header, then its data, are the header. -/
theorem take_fixed_append (h : ip.Extension) (d : Bytes) (hs : Shaped h d) :
    (headerOctets h d).take (fixedOf h) ++ d = headerOctets h d := by
  cases h with
  | HopByHop nh s => simp [headerOctets, fixedOf]
  | DestinationOptions nh s => simp [headerOctets, fixedOf]
  | Routing nh rt sl s => simp [headerOctets, fixedOf]
  | Fragment nh o m i =>
    obtain ⟨-, rfl⟩ := hs
    rw [List.take_of_length_le (by simp [headerOctets, natBytes_length, fixedOf])]
    simp
  | Authentication nh a b s => exact hs.elim

/-- The fixed octets of a laid-out header are `fixedOf h` of them. -/
theorem take_fixed_length (h : ip.Extension) (d : Bytes) (hs : Shaped h d) :
    ((headerOctets h d).take (fixedOf h)).length = fixedOf h := by
  have hl := headerOctets_length h d hs
  rw [List.length_take]
  omega

/-- The span of a header's data is as long as the span, in the octets it picks. -/
theorem spanOf_length (s : fictionet_codec.parse.Span) (l : Bytes) (h1 : s.start.val ≤ s.end.val)
    (h2 : s.end.val ≤ l.length) : (spanOf s l).length = s.end.val - s.start.val := by
  unfold spanOf
  simp only [List.length_drop, List.length_take]
  omega

end Ipv6EncodeBytes

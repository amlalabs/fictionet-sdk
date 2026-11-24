import Ipv6EncodeDefs
import Ipv6Write
import Ipv6EncodeBytes

/-! # Writing the octets of `ipv6::put_fields` and `ipv6::put_chain`

The steps the write proofs in `Ipv6EncodeWrite` use: one `Slice::update`, the
overwrite of a header's octets by `ipv6::put_fields`, and the span of octets a
header carries. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip
open Ipv6EncodeDefs
open Ipv6EncodeBytes

set_option autoImplicit false

namespace Ipv6EncodeWrite

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-- One `Slice::update`, as the overwrite of one octet. -/
theorem upd_spec (v : Slice U8) (i : Usize) (x : U8) (h : i.val < v.length) :
    v.update i x ⦃ nv => nv.val = Ipv4Write.wr v.val i.val [x] ∧ nv.length = v.length ⦄ := by
  apply WP.spec_mono (Slice.update_spec v i x h)
  rintro nv rfl
  refine ⟨?_, ?_⟩
  · rw [Slice.set_val_eq, Ipv4Write.set_wr _ _ _ h]
  · simp [Slice.length, Slice.set_val_eq]

/-- An overwrite of one more octet, after `w`, is the overwrite of `w ++ [x]`. -/
theorem wr_push (l : List U8) (a : Nat) (w : List U8) (x : U8) (b : Nat) (hb : b = a + w.length)
    (h : a + w.length + 1 ≤ l.length) :
    Ipv4Write.wr (Ipv4Write.wr l a w) b [x] = Ipv4Write.wr l a (w ++ [x]) := by
  subst hb
  exact Ipv4Write.wr_wr' _ _ _ _ _ rfl (by simpa using h)

theorem wire_slice (l : List U8) (s e : Nat) :
    (wire (l.slice s e)) = ((wire l).take e).drop s := by
  simp [List.slice, List.map_take, List.map_drop, List.drop_take]

theorem put_fields_wr (out : Slice U8) (at' : Usize) (h : ip.Extension) (size : Usize) (d : Bytes)
    (hs : Shaped h d) (hsize : size.val = (headerOctets h d).length)
    (hfit : at'.val + fixedOf h ≤ out.length) :
    ipv6.put_fields out at' h size ⦃ r => ∃ W : List U8,
      r.val = Ipv4Write.wr out.val at'.val W ∧ (wire W) = (headerOctets h d).take (fixedOf h) ⦄ := by
  have sl0 := slen out
  cases h with
  | HopByHop nh opts =>
    have hsz : size.val = 2 + d.length := by simp [headerOctets] at hsize; omega
    have hf2 : fixedOf (ip.Extension.HopByHop nh opts) = 2 := rfl
    rw [hf2] at hfit ⊢
    have hs' : (2 + d.length) % 8 = 0 ∧ 2 + d.length ≤ 2048 := hs
    have hsz8 : 8 ≤ size.val := by omega
    unfold ipv6.put_fields
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    simp only [lift, bind_ok]
    step with upd_spec out at' nh (by omega) as ⟨out1, hout1, hout1l⟩
    step as ⟨i2, hi2⟩
    step with upd_spec out1 i2 (UScalar.cast .U8 i1) (by omega) as ⟨out2, hout2, hout2l⟩
    refine ⟨[nh] ++ [UScalar.cast .U8 i1], ?_, ?_⟩
    · rw [hout2, hout1, hi2]
      exact wr_push out.val at'.val [nh] (UScalar.cast .U8 i1) (at'.val + 1) (by simp)
        (by simp; omega)
    · have hlen8 : (UScalar.cast .U8 i1).val = ((2 + d.length) / 8 - 1) % 256 := by
        rw [UScalar.cast_val_eq]; show i1.val % 256 = _; rw [hi1, hi, hsz]
      have htake : (headerOctets (ip.Extension.HopByHop nh opts) d).take 2 =
          [UInt8.ofNat nh.val, UInt8.ofNat ((2 + d.length) / 8 - 1)] := by
        simp [headerOctets]
      rw [htake]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil]
      rw [wire_ofNat nh, wire_u8 (UScalar.cast .U8 i1) ((2 + d.length) / 8 - 1) hlen8]
  | DestinationOptions nh opts =>
    have hsz : size.val = 2 + d.length := by simp [headerOctets] at hsize; omega
    have hf2 : fixedOf (ip.Extension.DestinationOptions nh opts) = 2 := rfl
    rw [hf2] at hfit ⊢
    have hs' : (2 + d.length) % 8 = 0 ∧ 2 + d.length ≤ 2048 := hs
    have hsz8 : 8 ≤ size.val := by omega
    unfold ipv6.put_fields
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    simp only [lift, bind_ok]
    step with upd_spec out at' nh (by omega) as ⟨out1, hout1, hout1l⟩
    step as ⟨i2, hi2⟩
    step with upd_spec out1 i2 (UScalar.cast .U8 i1) (by omega) as ⟨out2, hout2, hout2l⟩
    refine ⟨[nh] ++ [UScalar.cast .U8 i1], ?_, ?_⟩
    · rw [hout2, hout1, hi2]
      exact wr_push out.val at'.val [nh] (UScalar.cast .U8 i1) (at'.val + 1) (by simp)
        (by simp; omega)
    · have hlen8 : (UScalar.cast .U8 i1).val = ((2 + d.length) / 8 - 1) % 256 := by
        rw [UScalar.cast_val_eq]; show i1.val % 256 = _; rw [hi1, hi, hsz]
      have htake : (headerOctets (ip.Extension.DestinationOptions nh opts) d).take 2 =
          [UInt8.ofNat nh.val, UInt8.ofNat ((2 + d.length) / 8 - 1)] := by
        simp [headerOctets]
      rw [htake]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil]
      rw [wire_ofNat nh, wire_u8 (UScalar.cast .U8 i1) ((2 + d.length) / 8 - 1) hlen8]
  | Routing nh rt sl sp =>
    have hsz : size.val = 4 + d.length := by simp [headerOctets] at hsize; omega
    have hf4 : fixedOf (ip.Extension.Routing nh rt sl sp) = 4 := rfl
    rw [hf4] at hfit ⊢
    have hs' : (4 + d.length) % 8 = 0 ∧ 4 + d.length ≤ 2048 := hs
    have hsz8 : 8 ≤ size.val := by omega
    unfold ipv6.put_fields
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    simp only [lift, bind_ok]
    step with upd_spec out at' nh (by omega) as ⟨out1, hout1, hout1l⟩
    step as ⟨i2, hi2⟩
    step with upd_spec out1 i2 (UScalar.cast .U8 i1) (by omega) as ⟨out2, hout2, hout2l⟩
    step as ⟨i3, hi3⟩
    step with upd_spec out2 i3 rt (by omega) as ⟨out3, hout3, hout3l⟩
    step as ⟨i4, hi4⟩
    step with upd_spec out3 i4 sl (by omega) as ⟨out4, hout4, hout4l⟩
    have e2 : out2.val = Ipv4Write.wr out.val at'.val ([nh] ++ [UScalar.cast .U8 i1]) := by
      rw [hout2, hout1]
      exact wr_push out.val at'.val [nh] (UScalar.cast .U8 i1) i2.val (by simp [hi2])
        (by simp; omega)
    have e3 : out3.val = Ipv4Write.wr out.val at'.val ([nh] ++ [UScalar.cast .U8 i1] ++ [rt]) := by
      rw [hout3, e2]
      exact wr_push out.val at'.val ([nh] ++ [UScalar.cast .U8 i1]) rt i3.val (by simp [hi3])
        (by simp; omega)
    have e4 : out4.val = Ipv4Write.wr out.val at'.val
        ([nh] ++ [UScalar.cast .U8 i1] ++ [rt] ++ [sl]) := by
      rw [hout4, e3]
      exact wr_push out.val at'.val ([nh] ++ [UScalar.cast .U8 i1] ++ [rt]) sl i4.val
        (by simp [hi4]) (by simp; omega)
    refine ⟨_, e4, ?_⟩
    have hlen8 : (UScalar.cast .U8 i1).val = ((4 + d.length) / 8 - 1) % 256 := by
      rw [UScalar.cast_val_eq]; show i1.val % 256 = _; rw [hi1, hi, hsz]
    have htake : (headerOctets (ip.Extension.Routing nh rt sl sp) d).take 4 =
        [UInt8.ofNat nh.val, UInt8.ofNat ((4 + d.length) / 8 - 1), UInt8.ofNat rt.val,
          UInt8.ofNat sl.val] := by
      simp [headerOctets]
    rw [htake]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil]
    rw [wire_ofNat nh, wire_u8 (UScalar.cast .U8 i1) ((4 + d.length) / 8 - 1) hlen8, wire_ofNat rt,
      wire_ofNat sl]
  | Fragment nh o m ii =>
    obtain ⟨hoff, rfl⟩ := hs
    have hf8 : fixedOf (ip.Extension.Fragment nh o m ii) = 8 := rfl
    rw [hf8] at hfit ⊢
    have hsz8 : size.val = 8 := by
      rw [hsize]; simp [headerOctets, natBytes_length]
    unfold ipv6.put_fields
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    simp only [lift, bind_ok]
    step with fragment_octets_eq { next_header := nh, offset := o, more := m, identification := ii }
      hoff as ⟨octets, hoct⟩
    step as ⟨i2, hi2⟩
    step as ⟨s, back, hs1, hsl1, hback⟩
    have hl8 : octets.val.length = 8 := by simp
    have hArr : (Array.to_slice octets).length = 8 := by
      simp [Array.to_slice, Slice.length, hl8]
    step with core.slice.Slice.copy_from_slice.step_spec _ s (Array.to_slice octets)
      (by rw [hArr]; scalar_tac) as ⟨s2, hs2⟩
    refine ⟨octets.val, ?_, ?_⟩
    · rw [hback, hs2, Slice.setSlice!_val]
      simp only [Array.to_slice, Slice.from_val]
      rw [Ipv4Write.setSlice_wr _ _ _ (by omega)]
    · rw [List.take_of_length_le (by simp [headerOctets, natBytes_length])]
      rw [hoct]
      rfl
  | Authentication nh a b sp =>
    simp [Shaped] at hs

end Ipv6EncodeWrite

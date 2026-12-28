import FictionetRouter.Groups.header_read4
import CodecMeaning.Checksum.Folding
import Ipv4Decode
import RouterProofs.Effect.Header.Header4
import RouterProofs.Effect.Header.ValidSeen
import RouterProofs.Effect.Options.Quad
import RouterProofs.Effect.Options.Fault

/-! # Reading an IPv4 packet header

`header.read4` terminates on every byte slice and produces a `ValidSeen`
whose `octets` is a prefix of `bytes` of length `20..65535`, with `OptionsOk`
whenever `fault = none`. -/

open Aeneas Aeneas.Std Result fictionet_router FictionetSpec.Ip FictionetSpec.Ip.Witness

set_option autoImplicit false

namespace RouterProofs.Effect.Header

private theorem agrees_ok_or_option_bounds (p : Slice U8)
    (r : core.result.Result fictionet_proto_ip.ipv4.Header fictionet_proto_ip.ipv4.Error)
    (hag : Ipv4Decode.Agrees (p.val.map fun x => UInt8.ofBitVec x.bv) r)
    (hkeep : (∃ h, r = .Ok h) ∨ r = .Err .Option) :
    20 ≤ p.length ∧
    20 ≤ (p.val[0]!.val % 16) * 4 ∧
    (p.val[0]!.val % 16) * 4 ≤ p.length ∧
    (p.val[0]!.val % 16) * 4 ≤ p.val[2]!.val * 256 + p.val[3]!.val ∧
    p.val[2]!.val * 256 + p.val[3]!.val ≤ p.length := by
  set B := p.val.map fun x => UInt8.ofBitVec x.bv
  have hBlen : B.length = p.length := by simp [B, Slice.length]
  have hnot_pre : decode4 B ≠ .error .truncated ∧ decode4 B ≠ .error .badVersion ∧
      decode4 B ≠ .error .badIhl ∧ decode4 B ≠ .error .badChecksum ∧
      decode4 B ≠ .error .badTotalLength := by
    rcases hkeep with ⟨h, rfl⟩ | rfl
    · obtain ⟨d, hd, _⟩ := hag
      rw [hd]; simp
    · obtain ⟨e, he, hok, _⟩ := hag
      rw [he]
      cases e <;> simp [optionKind] at hok ⊢
  have h20 : 20 ≤ p.length := by
    by_contra hlt
    exact hnot_pre.1 (Ipv4Decode.decode4_short (by omega))
  have hn20 : ¬ B.length < 20 := by omega
  have hv4 : v4Version B = 4 := by
    by_contra hne
    exact hnot_pre.2.1 (Ipv4Decode.decode4_bad_version hn20 hne)
  have hihl5 : ¬ v4Ihl B < 5 := by
    intro hlt
    exact hnot_pre.2.2.1 (Ipv4Decode.decode4_bad_ihl hn20 hv4 hlt)
  have hcut : ¬ B.length < v4HeaderLen B := by
    intro hlt
    exact hnot_pre.1 (Ipv4Decode.decode4_header_cut hn20 hv4 hihl5 hlt)
  have hcs : ChecksumVerifies (B.take (v4HeaderLen B)) := by
    by_contra hbad
    exact hnot_pre.2.2.2.1 (Ipv4Decode.decode4_bad_checksum hn20 hv4 hihl5 hcut hbad)
  have htot_ge : ¬ v4TotalLength B < v4HeaderLen B := by
    intro hlt
    exact hnot_pre.2.2.2.2 (Ipv4Decode.decode4_bad_total_length hn20 hv4 hihl5 hcut hcs hlt)
  have htot_le : ¬ B.length < v4TotalLength B := by
    intro hlt
    exact hnot_pre.1 (Ipv4Decode.decode4_total_past_end hn20 hv4 hihl5 hcut hcs htot_ge hlt)
  have hplen : p.val.length = p.length := rfl
  have hb0 : byteAt B 0 = p.val[0]!.val := Ipv4Decode.byteAt_w p.val 0 (by omega)
  have hb2 : byteAt B 2 = p.val[2]!.val := Ipv4Decode.byteAt_w p.val 2 (by omega)
  have hb3 : byteAt B 3 = p.val[3]!.val := Ipv4Decode.byteAt_w p.val 3 (by omega)
  have hhl_eq : v4HeaderLen B = (p.val[0]!.val % 16) * 4 := by
    unfold v4HeaderLen v4Ihl
    rw [hb0]
  have htl_eq : v4TotalLength B = p.val[2]!.val * 256 + p.val[3]!.val := by
    unfold v4TotalLength
    rw [Ipv4Decode.be16_eq, hb2, hb3]
  refine ⟨h20, ?_, ?_, ?_, ?_⟩
  · unfold v4Ihl at hihl5; rw [hb0] at hihl5; omega
  · rw [← hhl_eq, ← hBlen]; omega
  · rw [← hhl_eq, ← htl_eq]; omega
  · rw [← htl_eq, ← hBlen]; omega

private theorem u16_from_be_bytes_pair (hi lo : U8) :
    (core.num.U16.from_be_bytes (Array.make 2#usize [hi, lo])).val =
      hi.val * 256 + lo.val := by
  rw [CodecMeaning.u16_from_be_bytes]
  simp [Array.make, Array.from_val, Wire.beNat]

private theorem read4_tail_spec (bytes : Slice U8)
    (h20 : 20 ≤ bytes.length)
    (hihl20 : 20 ≤ (bytes.val[0]!.val % 16) * 4)
    (hihl_le : (bytes.val[0]!.val % 16) * 4 ≤ bytes.length)
    (htot_ge : (bytes.val[0]!.val % 16) * 4 ≤ bytes.val[2]!.val * 256 + bytes.val[3]!.val)
    (htot_le : bytes.val[2]!.val * 256 + bytes.val[3]!.val ≤ bytes.length) :
    (do
      let i ← Slice.index_usize bytes 2#usize
      let i1 ← Slice.index_usize bytes 3#usize
      let i2 ← lift (core.num.U16.from_be_bytes (Array.make 2#usize [ i, i1 ]))
      let total ← lift (UScalar.cast .Usize i2)
      let hdr ← header.header4 bytes
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
          { «end» := total }
      let a ← options.quad bytes 12#usize
      let a1 ← options.quad bytes 16#usize
      let i3 ← Slice.index_usize bytes 8#usize
      let i4 := Slice.len hdr
      let o ← options.fault hdr
      ok (some
        {
          octets := s,
          source := (fictionet_core.addresses.Address.V4 a),
          destination := (fictionet_core.addresses.Address.V4 a1),
          hops := i3,
          is_plain := (i4 = fictionet_proto_ip.ipv4.HEADER_MIN),
          fault := o
        } : Option header.Seen)) ⦃ r =>
      match r with
      | none => True
      | some seen => ValidSeen seen ∧ seen.octets.length ≤ bytes.length ⦄ := by
  have hblen : bytes.val.length = bytes.length := rfl
  step as ⟨b2, hb2⟩
  have hb2_eq : b2 = bytes.val[2]! := by
    rw [hb2, getElem!_pos bytes.val 2 (by omega)]
  step as ⟨b3, hb3⟩
  have hb3_eq : b3 = bytes.val[3]! := by
    rw [hb3, getElem!_pos bytes.val 3 (by omega)]
  simp only [lift, bind_ok]
  have htot_val : (UScalar.cast .Usize (core.num.U16.from_be_bytes (Array.make 2#usize [b2, b3]))).val =
      bytes.val[2]!.val * 256 + bytes.val[3]!.val := by
    rw [U16.cast_Usize_val_eq, u16_from_be_bytes_pair, hb2_eq, hb3_eq]
  have htot_lt : bytes.val[2]!.val * 256 + bytes.val[3]!.val ≤ 65535 := by
    have h2b : bytes.val[2]!.val < 256 := bytes.val[2]!.hBounds
    have h3b : bytes.val[3]!.val < 256 := bytes.val[3]!.hBounds
    omega
  step with header4_spec bytes (by omega) hihl_le as ⟨hdr, hhdr_len, hhdr_60, hhdr_val⟩
  step as ⟨s, hs⟩
  have hs_take : s.val = bytes.val.take (bytes.val[2]!.val * 256 + bytes.val[3]!.val) := by
    rw [hs, htot_val]; simp [List.slice]
  have hsl : s.length = bytes.val[2]!.val * 256 + bytes.val[3]!.val := by
    show s.val.length = _
    rw [hs_take, List.length_take]; omega
  have hs0 : s.val[0]! = bytes.val[0]! := by
    rw [hs_take, List.getElem!_eq_getElem?_getD,
      List.getElem?_take_of_lt (by omega : 0 < bytes.val[2]!.val * 256 + bytes.val[3]!.val),
      ← List.getElem!_eq_getElem?_getD]
  step with RouterProofs.Effect.Options.quad_spec bytes 12#usize
    (by have : (12#usize).val = 12 := rfl; omega) as ⟨a, _⟩
  step with RouterProofs.Effect.Options.quad_spec bytes 16#usize
    (by have : (16#usize).val = 16 := rfl; omega) as ⟨a1, _⟩
  step with Slice.index_usize_spec bytes 8#usize
    (by have : (8#usize).val = 8 := rfl; omega) as ⟨i3, _⟩
  step with RouterProofs.Effect.Options.fault_spec hdr (by omega) hhdr_60 as ⟨o, ho⟩
  refine ⟨Or.inl ⟨a, a1, rfl, rfl, by show 20 ≤ s.length; omega, by show s.length ≤ 65535; omega,
    by show 20 ≤ (s.val[0]!.val % 16) * 4; rw [hs0]; exact hihl20,
    by show (s.val[0]!.val % 16) * 4 ≤ s.length; rw [hs0]; omega, ?_, ?_⟩,
    by show s.length ≤ bytes.length; omega⟩
  · have hmin : (fictionet_proto_ip.ipv4.HEADER_MIN : Usize).val = 20 := by
      unfold fictionet_proto_ip.ipv4.HEADER_MIN; rfl
    show decide (Slice.len hdr = fictionet_proto_ip.ipv4.HEADER_MIN) =
        decide ((s.val[0]!.val % 16) * 4 = 20)
    rw [hs0]
    by_cases heq : (bytes.val[0]!.val % 16) * 4 = 20
    · rw [heq, show Slice.len hdr = fictionet_proto_ip.ipv4.HEADER_MIN from
        UScalar.eq_of_val_eq (by rw [Slice.len_val, hhdr_len, heq, hmin]),
        decide_eq_true rfl, decide_eq_true rfl]
    · simp only [heq, decide_false, decide_eq_false_iff_not]
      intro hc
      apply heq
      have := congrArg UScalar.val hc
      rw [Slice.len_val, hhdr_len, hmin] at this
      exact this
  · intro ho_none h' hh'
    have hh'_spec := header4_spec s (by omega) (by rw [hs0]; omega)
    rw [hh', WP.spec_ok] at hh'_spec
    have hsame : h' = hdr := (Slice.eq_iff h' hdr).mpr <| by
      rw [hh'_spec.2.2, hh'_spec.1, hs0, ← hhdr_len, hhdr_val, hs_take, List.take_take,
        Nat.min_eq_left (by omega)]
    rw [hsame]
    exact ho ho_none

theorem read4_spec (bytes : Slice U8) :
    header.read4 bytes ⦃ r =>
      match r with
      | none => True
      | some seen => ValidSeen seen ∧ seen.octets.length ≤ bytes.length ⦄ := by
  unfold header.read4
  step with Ipv4Decode.decode_spec bytes as ⟨r, hr⟩
  cases r with
  | Ok h =>
    obtain ⟨h20, hihl20, hihl_le, htot_ge, htot_le⟩ :=
      agrees_ok_or_option_bounds bytes (.Ok h) hr (Or.inl ⟨h, rfl⟩)
    exact read4_tail_spec bytes h20 hihl20 hihl_le htot_ge htot_le
  | Err e =>
    cases e with
    | Option =>
      obtain ⟨h20, hihl20, hihl_le, htot_ge, htot_le⟩ :=
        agrees_ok_or_option_bounds bytes (.Err .Option) hr (Or.inr rfl)
      exact read4_tail_spec bytes h20 hihl20 hihl_le htot_ge htot_le
    | Truncated | BadVersion | BadIhl | BadChecksum | BadTotalLength =>
      simp [WP.spec_ok]

end RouterProofs.Effect.Header

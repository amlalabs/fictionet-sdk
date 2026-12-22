import IpLayer.Lemmas.V6.Field.ExtNextField
import Ipv6Walk.Constants

/-! # IP layer proofs: V6 Field

This file: `decode_field_unrecognized`, `decode_walk_ok`, `firstHeaderEnd_isSome_eq_chainComplete`, `frag_end_fragment_props`, `ah_never_next`, `esp_never_next`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6
open scoped Classical

section
open fictionet_proto_ip

/-- When `ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h)` with `h.tail = .Upper pr at_` and `pr ≠ 58`,
then `h.field.val < h.end.val` and in the config `cfg'` where `pr` is no longer
recognized as an upper protocol, `Ipv6HasError cfg' (wire p.val) (.nextHeaderUnrecognized h.field.val)`. -/
theorem decode_field_unrecognized (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (p : Slice U8) (h : ipv6.Packet) (pr : U8) (at_ : Usize)
    (hdec : ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h)) (htail : h.tail = .Upper pr at_) (hpr58 : pr.val ≠ 58) :
    h.field.val < h.end.val ∧
      let cfg' : HostConfig :=
        { hostOf c e4 e6 g4 g6 with upper6 := fun n => decide (n ≠ pr.val) && (hostOf c e4 e6 g4 g6).upper6 n }
      Ipv6HasError (protocolConfig6 cfg') (wire p.val) (.nextHeaderUnrecognized h.field.val) := by
  let cfg' : HostConfig :=
    { hostOf c e4 e6 g4 g6 with upper6 := fun n => decide (n ≠ pr.val) && (hostOf c e4 e6 g4 g6).upper6 n }
  -- Use `ipv6_packet_decode` for the basic header facts:
  have hspec := Ipv6Walk.ipv6_packet_decode p
  rw [hdec, WP.spec_ok] at hspec
  obtain ⟨m, hmean, hmtail, hend_eq, hsrc_eq, hdst_eq⟩ := hspec
  have hcond : (wire p.val).length ≥ 40 ∧ (wire p.val).length ≥ 40 + v6PacketPayloadLength (wire p.val) ∧
      v6Version (wire p.val) = 6 := by
    unfold ipv6Meaning at hmean
    by_contra hc
    have hneg : ¬ ((List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
        (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
        v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6) := hc
    rw [v6_if_f hneg] at hmean; cases hmean
  have h40 : 40 ≤ p.length := by simpa [Slice.length] using hcond.1
  have hfit : 40 + v6PacketPayloadLength (wire p.val) ≤ p.length := by simpa [Slice.length] using hcond.2.1
  have hno_mj : ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
      v6ValidJumboField (wire p.val) = none) := by
    intro hmj
    have hcond' : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
        (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
        v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6 := hcond
    have hmj' : v6PayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 0 ∧
        v6NextHeader (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = nhHopByHop ∧
        v6ValidJumboField (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = none := hmj
    unfold ipv6Meaning ipv6Walk at hmean
    rw [v6_if_t hcond', v6_if_t hmj'] at hmean
    by_cases h42 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length < 42
    · rw [v6_if_t h42] at hmean; cases hmean
    · rw [v6_if_f h42] at hmean
      by_cases h48 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length <
          48 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 41
      · rw [v6_if_t h48] at hmean; cases hmean
      · rw [v6_if_f h48] at hmean; dsimp only at hmean
        cases hws : (walkOptions { recognizesOption := fun _ => false, recognizesUpper := fun _ => true, upperHeaderLen := fun _ => 0 }
            true 40 0 42 (slice (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 42
            (6 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 41))).stop <;>
          (rw [hws] at hmean; cases hmean)
  -- Show `h.field` came from `ipv6.walk fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd`:
  have hwalk_ok : ∃ bd : ipv6.Bounds, bd.end = h.end ∧ bd.end.val ≤ p.length ∧
      bd.end.val = 40 + bd.payload.val ∧ bd.payload.val = v6PacketPayloadLength (wire p.val) ∧
      bd.base.val = v6PayloadLength (wire p.val) ∧
      ipv6.walk fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd = ok (.Ok (h.tail, h.field)) := by
    unfold ipv6.decode at hdec
    rw [ProtoIp.ipv6_HEADER_eq] at hdec
    have hn40 : ¬ Slice.len p < 40#usize := by scalar_tac
    simp only [hn40, ↓reduceIte] at hdec
    obtain ⟨b0, hb0, hb0v⟩ := ok_of_spec (Ipv6Walk.idx_spec p 0#usize (by scalar_tac))
    obtain ⟨ver, hver, hverv, _⟩ := ok_of_spec (U8.ShiftRight_IScalar_spec b0 4#i32 (by decide) (by decide))
    have hver6 : ver = 6#u8 := UScalar.eq_of_val_eq (by
      rw [hverv, Nat.shiftRight_eq_div_pow, hb0v]; exact hcond.2.2)
    obtain ⟨base16, hbase16, hbase16v⟩ := ok_of_spec (Ipv6Walk.be16_spec p 4#usize (by scalar_tac))
    obtain ⟨nh, hnh, hnhv⟩ := ok_of_spec (Ipv6Walk.idx_spec p 6#usize (by scalar_tac))
    have h48 : (40#usize : Usize) + 8#usize = ok 48#usize := by
      obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.add_spec (x := 40#usize) (y := 8#usize) (by scalar_tac))
      rw [hv, show v = 48#usize from UScalar.eq_of_val_eq hvv]
    rw [hb0, bind_ok, hver, bind_ok, v6_if_f (by simp [hver6]), hbase16, bind_ok, lift, bind_ok,
      hnh, bind_ok, h48, bind_ok] at hdec
    set base : Usize := UScalar.cast .Usize base16
    have hbasev : base.val = v6PayloadLength (wire p.val) := by
      rw [U16.cast_Usize_val_eq, hbase16v]; rfl
    -- Skip past the early HBH check (either branch leads to `payload_length` since `hdec = ok (.Ok h)`):
    have htail_dec : (do
        let payload ← ipv6.payload_length p base
        let i13 := Slice.len p
        let i14 ← i13 - 40#usize
        if i14 < payload then ok (core.result.Result.Err ipv6.Error.Truncated)
        else if ((base = 0#usize) && (nh = ipv6.HOP_BY_HOP)) && (payload <= ipv6.PAYLOAD_MAX)
          then do let e ← ipv6.missing_jumbo fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p; ok (core.result.Result.Err e)
          else do
            let i15 ← 40#usize + payload
            let r1 ← ipv6.walk fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p { «end» := i15, payload, base }
            match r1 with
            | core.result.Result.Ok p1 =>
              let (tail, field) := p1
              let i16 ← ipv6.be128 p 8#usize
              let i17 ← ipv6.be128 p 24#usize
              ok (core.result.Result.Ok ({ «end» := i15, tail, field, source := i16, destination := i17 } : ipv6.Packet))
            | core.result.Result.Err error => ok (core.result.Result.Err error)) = ok (core.result.Result.Ok h) := by
      by_cases hcand : ((base = 0#usize) && (nh = ipv6.HOP_BY_HOP)) && (Slice.len p >= 48#usize)
      · simp only [hcand, ↓reduceIte] at hdec
        have h41 : (40#usize : Usize) + 1#usize = ok 41#usize := by
          obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.add_spec (x := 40#usize) (y := 1#usize) (by scalar_tac))
          rw [hv, show v = 41#usize from UScalar.eq_of_val_eq hvv]
        rw [h41, bind_ok] at hdec
        have hge48 : 48 ≤ p.length := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hcand; scalar_tac
        obtain ⟨b41, hb41, _⟩ := ok_of_spec (Ipv6Walk.idx_spec p 41#usize (by scalar_tac))
        obtain ⟨x1, hx1, hx1v⟩ := ok_of_spec (UScalar.mul_spec (x := 8#usize) (y := UScalar.cast .Usize b41) (by
          rw [U8.cast_Usize_val_eq]; have := u8_lt b41; scalar_tac))
        obtain ⟨he, hhe, _⟩ := ok_of_spec (UScalar.add_spec (x := 48#usize) (y := x1) (by
          rw [hx1v, U8.cast_Usize_val_eq]; have := u8_lt b41; scalar_tac))
        rw [hb41, bind_ok, lift, bind_ok, hx1, bind_ok, hhe, bind_ok] at hdec
        by_cases hle_e : Slice.len p >= he
        · simp only [hle_e, ↓reduceIte] at hdec
          have h42 : (40#usize : Usize) + 2#usize = ok 42#usize := by
            obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.add_spec (x := 40#usize) (y := 2#usize) (by scalar_tac))
            rw [hv, show v = 42#usize from UScalar.eq_of_val_eq hvv]
          rw [h42, bind_ok] at hdec
          cases ho : ipv6.options fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p 42#usize he ipv6.Carrier.HopByHop 0#usize with
          | ret res =>
            rw [ho, bind_ok] at hdec
            cases res with
            | Ok _ => exact hdec
            | Err _ => simp at hdec
          | vis _ _ => rw [ho] at hdec; simp at hdec
          | div => rw [ho] at hdec; simp at hdec
        · simp only [hle_e, ↓reduceIte] at hdec; exact hdec
      · simp only [hcand] at hdec; exact hdec
    obtain ⟨pay, hpay, hpayv⟩ := ok_of_spec (Ipv6Walk.payload_length_spec p base h40 hbasev)
    obtain ⟨rem, hrem, hremv⟩ := ok_of_spec (UScalar.sub_spec (x := Slice.len p) (y := 40#usize) (by scalar_tac))
    rw [hpay, bind_ok] at htail_dec
    dsimp only at htail_dec
    rw [hrem, bind_ok] at htail_dec
    have hnot_lt : ¬ rem < pay := by
      intro hlt; rw [v6_if_t hlt] at htail_dec; simp at htail_dec
    have hnot_mj : ¬ (((base = 0#usize) && (nh = ipv6.HOP_BY_HOP)) && (pay <= ipv6.PAYLOAD_MAX)) = true := by
      intro hmj; rw [v6_if_f hnot_lt, v6_if_t hmj] at htail_dec
      cases hmj_e : ipv6.missing_jumbo fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p with
      | ret _ => rw [hmj_e, bind_ok] at htail_dec; simp at htail_dec
      | vis _ _ => rw [hmj_e] at htail_dec; simp at htail_dec
      | div => rw [hmj_e] at htail_dec; simp at htail_dec
    rw [v6_if_f hnot_lt, v6_if_f hnot_mj] at htail_dec
    obtain ⟨i15, hi15, hi15v⟩ := ok_of_spec (UScalar.add_spec (x := 40#usize) (y := pay) (by scalar_tac))
    rw [hi15, bind_ok] at htail_dec
    cases hw : ipv6.walk fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p { «end» := i15, payload := pay, base := base } with
    | ret res =>
      rw [hw, bind_ok] at htail_dec
      cases res with
      | Err _ => simp at htail_dec
      | Ok tf =>
        rcases tf with ⟨t1, f1⟩
        obtain ⟨s128, hs128, _⟩ := ok_of_spec (Ipv6Walk.be128_spec p 8#usize (by scalar_tac))
        obtain ⟨d128, hd128, _⟩ := ok_of_spec (Ipv6Walk.be128_spec p 24#usize (by scalar_tac))
        change (do
          let i16 ← ipv6.be128 p 8#usize
          let i17 ← ipv6.be128 p 24#usize
          ok (core.result.Result.Ok ({ «end» := i15, tail := t1, field := f1, source := i16, destination := i17 } : ipv6.Packet))) =
          ok (core.result.Result.Ok h) at htail_dec
        rw [hs128, bind_ok, hd128, bind_ok, ok.injEq, core.result.Result.Ok.injEq] at htail_dec
        subst htail_dec
        have h40_v : (40#usize : Usize).val = 40 := rfl
        have hplen_v : (Slice.len p).val = p.length := rfl
        rw [h40_v] at hi15v hremv
        rw [hplen_v] at hremv
        have hpay_le : pay.val ≤ p.length - 40 := by
          by_contra hlt
          exact hnot_lt (by show rem.val < pay.val; omega)
        exact ⟨{ «end» := i15, payload := pay, base := base }, rfl, by dsimp only; omega, by dsimp only; omega, hpayv, hbasev, hw⟩
    | vis _ _ => rw [hw] at htail_dec; simp at htail_dec
    | div => rw [hw] at htail_dec; simp at htail_dec
  obtain ⟨bd, hbd_end, hbd_le, hbd_40, hbd_pay, hbd_base, hwalk⟩ := hwalk_ok
  -- Check `walkChain cfg'` matches `cfg'`:
  have hopt_cfg' : ∀ n, (protocolConfig6 cfg').recognizesOption n = Ipv6Walk.C.recognizesOption n := fun _ => rfl
  -- Note: `walkChain` only queries `recognizesUpper` when `nh ∉ {59, 0, 60, 43, 44, 51, 50, 58}`,
  -- where `(protocolConfig6 cfg').recognizesUpper n = decide (n ≠ pr.val)`!
  let cfg2 : Ipv6Config :=
    { recognizesOption := fun _ => false
      recognizesUpper := fun n => decide (n ≠ pr.val)
      upperHeaderLen := (protocolConfig6 cfg').upperHeaderLen }
  have hwc_cfg'_eq : ∀ (l : Bytes) (pl nh nhPos pos basePl : Nat) (fromHdr : Bool),
      (walkChain (protocolConfig6 cfg') pl nh nhPos fromHdr pos l basePl).result =
        (walkChain cfg2 pl nh nhPos fromHdr pos l basePl).result := by
    intro l
    refine v6_bytes_strong_rec (P := fun l => ∀ (pl nh nhPos pos basePl : Nat) (fromHdr : Bool),
        (walkChain (protocolConfig6 cfg') pl nh nhPos fromHdr pos l basePl).result =
          (walkChain cfg2 pl nh nhPos fromHdr pos l basePl).result) (fun l ih => ?_) l
    intro pl nh nhPos pos basePl fromHdr
    conv_lhs => rw [walkChain.eq_def]
    conv_rhs => rw [walkChain.eq_def]
    by_cases c1 : nh = nhNoNext
    · rw [v6_if_t c1, v6_if_t c1]
    rw [v6_if_f c1, v6_if_f c1]
    by_cases c2 : nh = nhHopByHop ∧ ¬ fromHdr
    · rw [v6_if_t c2, v6_if_t c2]
    rw [v6_if_f c2, v6_if_f c2]
    by_cases c3 : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
    · rw [v6_if_t c3, v6_if_t c3]
      by_cases hl2 : l.length < 2
      · rw [v6_if_t hl2, v6_if_t hl2]
      rw [v6_if_f hl2, v6_if_f hl2]
      by_cases hfit : 8 + 8 * byteAt l 1 ≤ l.length
      · rw [v6_dif_t hfit, v6_dif_t hfit]
        by_cases h43 : nh = nhRouting
        · rw [v6_if_t h43, v6_if_t h43]
          by_cases hsl : byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) 1 ≠ 0
          · rw [v6_if_t hsl, v6_if_t hsl]
          · rw [v6_if_f hsl, v6_if_f hsl]
            exact ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega) _ _ _ _ _ _
        · rw [v6_if_f h43, v6_if_f h43]; dsimp only
          rw [walkOptions_congr_opt (protocolConfig6 cfg') cfg2 (fun _ => rfl)]
          cases (walkOptions cfg2 (decide (nh = nhHopByHop)) pos basePl (pos + 2)
            (slice l 2 (8 + 8 * byteAt l 1 - 2))).stop
          · exact ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega) _ _ _ _ _ _
          · rfl
      · rw [v6_dif_f hfit, v6_dif_f hfit]
    rw [v6_if_f c3, v6_if_f c3]
    by_cases c4 : nh = nhFragment
    · rw [v6_if_t c4, v6_if_t c4]
      by_cases hpl : pl > 65535
      · rw [v6_if_t hpl, v6_if_t hpl]
      rw [v6_if_f hpl, v6_if_f hpl]
      by_cases hl8 : l.length < 8
      · rw [v6_dif_t hl8, v6_dif_t hl8]
      rw [v6_dif_f hl8, v6_dif_f hl8]
      by_cases h00 : be16 l 2 / 8 = 0 ∧ byteAt l 0 = nhHopByHop
      · rw [v6_if_t h00, v6_if_t h00]
      rw [v6_if_f h00, v6_if_f h00]
      by_cases hatom : be16 l 2 / 8 = 0 ∧ ¬ be16 l 2 % 2 = 1
      · rw [v6_if_t hatom, v6_if_t hatom]
        exact ih (l.drop 8) (by simp [List.length_drop]; omega) _ _ _ _ _ _
      · rw [v6_if_f hatom, v6_if_f hatom]
        have hcc : chainComplete (protocolConfig6 cfg') (byteAt l 0) (l.drop 8) =
            chainComplete cfg2 (byteAt l 0) (l.drop 8) := by
          have hup_eq : ∀ n, (protocolConfig6 cfg').upperHeaderLen n = cfg2.upperHeaderLen n := fun _ => rfl
          unfold chainComplete
          congr 1
          have hch : ∀ nh_ b_, chainHeaderSize (protocolConfig6 cfg') nh_ b_ = chainHeaderSize cfg2 nh_ b_ := by
            intro nh_ b_
            refine v6_bytes_strong_rec (P := fun b_ => ∀ nh_, chainHeaderSize (protocolConfig6 cfg') nh_ b_ = chainHeaderSize cfg2 nh_ b_) (fun b_ ih_ nh_ => ?_) b_ nh_
            conv_lhs => rw [chainHeaderSize.eq_def]
            conv_rhs => rw [chainHeaderSize.eq_def]
            by_cases k0 : nh_ = nhNoNext
            · rw [v6_if_t k0, v6_if_t k0]
            rw [v6_if_f k0, v6_if_f k0]
            by_cases k1 : nh_ = nhHopByHop ∨ nh_ = nhRouting ∨ nh_ = nhDestination ∨ nh_ = nhFragment ∨ nh_ = nhAuth
            · rw [v6_if_t k1, v6_if_t k1]
              by_cases hlt : b_.length < 2
              · rw [v6_if_t hlt, v6_if_t hlt]
              rw [v6_if_f hlt, v6_if_f hlt]
              by_cases hfit : extSize nh_ (byteAt b_ 1) ≤ b_.length
              · rw [v6_dif_t hfit, v6_dif_t hfit]
                have hpos : 0 < extSize nh_ (byteAt b_ 1) := by unfold extSize; split_ifs <;> omega
                rw [ih_ (b_.drop (extSize nh_ (byteAt b_ 1))) (by simp [List.length_drop]; omega)]
              · rw [v6_dif_f hfit, v6_dif_f hfit]
            · rw [v6_if_f k1, v6_if_f k1]
              unfold upperHeaderSize; rw [hup_eq]
          rw [hch]
        simp only [hcc]
    rw [v6_if_f c4, v6_if_f c4]
    by_cases c5 : nh = nhAuth
    · rw [v6_if_t c5, v6_if_t c5]
    rw [v6_if_f c5, v6_if_f c5]
    by_cases c6 : nh = 50
    · rw [v6_if_t c6, v6_if_t c6]
    rw [v6_if_f c6, v6_if_f c6]
    have hru : (nh = nhIcmpv6 ∨ (protocolConfig6 cfg').recognizesUpper nh = true) ↔
        (nh = nhIcmpv6 ∨ cfg2.recognizesUpper nh = true) := by
      simp only [protocolConfig6, cfg', cfg2, hostOf, RfcFormIpReading.ipHostOf, Bool.and_eq_true,
        decide_eq_true_eq, nhIcmpv6, nhAuth] at c5 c6 ⊢
      omega
    by_cases hr : nh = nhIcmpv6 ∨ cfg2.recognizesUpper nh = true
    · rw [v6_if_t (hru.mpr hr), v6_if_t hr]
    · have hr' : ¬ (nh = nhIcmpv6 ∨ (protocolConfig6 cfg').recognizesUpper nh = true) := fun h => hr (hru.mp h)
      rw [v6_if_f hr', v6_if_f hr]
  -- Run `walk_loop_field_unrec` on `hwalk`:
  unfold ipv6.walk at hwalk
  obtain ⟨nx0, hnx0, hnx0v⟩ := ok_of_spec (Ipv6Walk.idx_spec p 6#usize (by scalar_tac))
  change nx0.val = byteAt (wire p.val) 6 at hnx0v
  rw [hnx0, bind_ok, ProtoIp.ipv6_HEADER_eq] at hwalk
  have h40_v : (40#usize : Usize).val = 40 := rfl
  have h6_v : (6#usize : Usize).val = 6 := rfl
  obtain ⟨g0, hg0, hg0_rel, hg0_next, hg0_end⟩ :=
    ok_of_spec (step_field_spec p bd nx0 40#usize 6#usize true hbd_le (by omega) (by omega) hbd_40 pr hpr58 cfg2 (fun _ => rfl) (fun _ => rfl))
  rw [hg0, bind_ok] at hwalk
  obtain ⟨⟨fld1, g1⟩, hloop, hloop_post⟩ := ok_of_spec (walk_loop_field_unrec p bd hbd_le hbd_40 pr hpr58 cfg2
    (fun _ => rfl) (fun _ => rfl) (bd.end.val - 40) g0 nx0 40#usize 6#usize true (by omega) (by omega) (by omega)
    (by omega) hg0_rel hg0_next hg0_end)
  rw [hloop, bind_ok] at hwalk
  change (match g1 with
    | ipv6.Step.Next _ _ _ => ok (core.result.Result.Err ipv6.Error.Truncated)
    | ipv6.Step.End tail => ok (core.result.Result.Ok (tail, fld1))
    | ipv6.Step.Refused error => ok (core.result.Result.Err error)) =
    ok (core.result.Result.Ok (h.tail, h.field)) at hwalk
  cases g1 with
  | Next _ _ _ => simp at hwalk
  | Refused _ => simp at hwalk
  | End t1 =>
    simp only [ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at hwalk
    obtain ⟨ht1, hf1⟩ := hwalk
    subst hf1
    have hgt := hloop_post at_ (by rw [ht1, htail])
    refine ⟨by rw [← hbd_end]; exact hgt.1, ?_⟩
    have hres_cfg2 : (ipv6Walk cfg2 (wire p.val)).result = .error [.nextHeaderUnrecognized h.field.val] := by
      unfold ipv6Walk v6Payload
      rw [v6_if_f hno_mj]
      unfold v6NextHeader
      have hseg_eq : slice (wire p.val) 40 (v6PacketPayloadLength (wire p.val)) =
          Ipv6Walk.seg (wire p.val) 40 bd.end.val := by
        rw [Ipv6Walk.slice_seg, hbd_40, hbd_pay]
      rw [hseg_eq, ← hbd_pay, ← hbd_base, ← hnx0v]
      have hgt2 := hgt.2
      rw [h40_v, h6_v] at hgt2
      exact hgt2
    have hres_cfg' : (ipv6Walk (protocolConfig6 cfg') (wire p.val)).result = .error [.nextHeaderUnrecognized h.field.val] := by
      unfold ipv6Walk at hres_cfg2 ⊢
      simp only [hno_mj, ↓reduceIte] at hres_cfg2 ⊢
      rw [hwc_cfg'_eq]
      exact hres_cfg2
    unfold Ipv6HasError
    refine ⟨hcond.1, hcond.2.2, Or.inr ⟨hcond.2.1, Or.inr ⟨[.nextHeaderUnrecognized h.field.val], hres_cfg', List.mem_singleton_self _⟩⟩⟩

/-- What a successful `ipv6.decode` of `p` into `h` shows: the fixed header is sound and the walk from its bounds gives `h`. -/
structure DecodeWalkOk (p : Slice U8) (h : ipv6.Packet) : Prop where
  length_ge_40 : (wire p.val).length ≥ 40
  length_ge_payload : (wire p.val).length ≥ 40 + v6PacketPayloadLength (wire p.val)
  version : v6Version (wire p.val) = 6
  no_missing_jumbo : ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
      v6ValidJumboField (wire p.val) = none)
  bounds : ∃ bd : ipv6.Bounds, bd.end = h.end ∧ bd.end.val ≤ p.length ∧
      bd.end.val = 40 + bd.payload.val ∧ bd.payload.val = v6PacketPayloadLength (wire p.val) ∧
      bd.base.val = v6PayloadLength (wire p.val) ∧
      ipv6.walk fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd = ok (.Ok (h.tail, h.field))

theorem decode_walk_ok (p : Slice U8) (h : ipv6.Packet)
    (hdec : ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h)) :
    DecodeWalkOk p h := by
  have hspec := Ipv6Walk.ipv6_packet_decode p
  rw [hdec, WP.spec_ok] at hspec
  obtain ⟨m, hmean, _, _, _, _⟩ := hspec
  have hcond : (wire p.val).length ≥ 40 ∧ (wire p.val).length ≥ 40 + v6PacketPayloadLength (wire p.val) ∧
      v6Version (wire p.val) = 6 := by
    unfold ipv6Meaning at hmean
    by_contra hc
    have hneg : ¬ ((List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
        (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
        v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6) := hc
    rw [v6_if_f hneg] at hmean; cases hmean
  have h40 : 40 ≤ p.length := by simpa [Slice.length] using hcond.1
  have hno_mj : ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
      v6ValidJumboField (wire p.val) = none) := by
    intro hmj
    have hcond' : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
        (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
        v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6 := hcond
    have hmj' : v6PayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 0 ∧
        v6NextHeader (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = nhHopByHop ∧
        v6ValidJumboField (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = none := hmj
    unfold ipv6Meaning ipv6Walk at hmean
    rw [v6_if_t hcond', v6_if_t hmj'] at hmean
    by_cases h42 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length < 42
    · rw [v6_if_t h42] at hmean; cases hmean
    · rw [v6_if_f h42] at hmean
      by_cases h48 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length <
          48 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 41
      · rw [v6_if_t h48] at hmean; cases hmean
      · rw [v6_if_f h48] at hmean; dsimp only at hmean
        cases hws : (walkOptions { recognizesOption := fun _ => false, recognizesUpper := fun _ => true, upperHeaderLen := fun _ => 0 }
            true 40 0 42 (slice (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 42
            (6 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 41))).stop <;>
          (rw [hws] at hmean; cases hmean)
  refine
    { length_ge_40 := hcond.1
      length_ge_payload := hcond.2.1
      version := hcond.2.2
      no_missing_jumbo := hno_mj
      bounds := ?_ }
  unfold ipv6.decode at hdec; rw [ProtoIp.ipv6_HEADER_eq] at hdec
  have hn40 : ¬ Slice.len p < 40#usize := by scalar_tac
  simp only [hn40, ↓reduceIte] at hdec
  obtain ⟨b0, hb0, hb0v⟩ := ok_of_spec (Ipv6Walk.idx_spec p 0#usize (by scalar_tac))
  obtain ⟨ver, hver, hverv, _⟩ := ok_of_spec (U8.ShiftRight_IScalar_spec b0 4#i32 (by decide) (by decide))
  have hver6 : ver = 6#u8 := UScalar.eq_of_val_eq (by rw [hverv, Nat.shiftRight_eq_div_pow, hb0v]; exact hcond.2.2)
  obtain ⟨base16, hbase16, hbase16v⟩ := ok_of_spec (Ipv6Walk.be16_spec p 4#usize (by scalar_tac))
  obtain ⟨nh, hnh, hnhv⟩ := ok_of_spec (Ipv6Walk.idx_spec p 6#usize (by scalar_tac))
  have h48 : (40#usize : Usize) + 8#usize = ok 48#usize := by
    obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.add_spec (x := 40#usize) (y := 8#usize) (by scalar_tac))
    rw [hv, show v = 48#usize from UScalar.eq_of_val_eq hvv]
  rw [hb0, bind_ok, hver, bind_ok, v6_if_f (by simp [hver6]), hbase16, bind_ok, lift, bind_ok,
    hnh, bind_ok, h48, bind_ok] at hdec
  set base : Usize := UScalar.cast .Usize base16
  have hbasev : base.val = v6PayloadLength (wire p.val) := by rw [U16.cast_Usize_val_eq, hbase16v]; rfl
  have htail_dec : (do
      let payload ← ipv6.payload_length p base
      let i13 := Slice.len p
      let i14 ← i13 - 40#usize
      if i14 < payload then ok (core.result.Result.Err ipv6.Error.Truncated)
      else if ((base = 0#usize) && (nh = ipv6.HOP_BY_HOP)) && (payload <= ipv6.PAYLOAD_MAX)
        then do let e ← ipv6.missing_jumbo fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p; ok (core.result.Result.Err e)
        else do
          let i15 ← 40#usize + payload
          let r1 ← ipv6.walk fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p { «end» := i15, payload, base }
          match r1 with
          | core.result.Result.Ok p1 =>
            let (tail, field) := p1
            let i16 ← ipv6.be128 p 8#usize
            let i17 ← ipv6.be128 p 24#usize
            ok (core.result.Result.Ok ({ «end» := i15, tail, field, source := i16, destination := i17 } : ipv6.Packet))
          | core.result.Result.Err error => ok (core.result.Result.Err error)) = ok (core.result.Result.Ok h) := by
    by_cases hcand : ((base = 0#usize) && (nh = ipv6.HOP_BY_HOP)) && (Slice.len p >= 48#usize)
    · simp only [hcand, ↓reduceIte] at hdec
      have h41 : (40#usize : Usize) + 1#usize = ok 41#usize := by
        obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.add_spec (x := 40#usize) (y := 1#usize) (by scalar_tac))
        rw [hv, show v = 41#usize from UScalar.eq_of_val_eq hvv]
      rw [h41, bind_ok] at hdec
      have hge48 : 48 ≤ p.length := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hcand; scalar_tac
      obtain ⟨b41, hb41, _⟩ := ok_of_spec (Ipv6Walk.idx_spec p 41#usize (by scalar_tac))
      obtain ⟨x1, hx1, hx1v⟩ := ok_of_spec (UScalar.mul_spec (x := 8#usize) (y := UScalar.cast .Usize b41) (by
        rw [U8.cast_Usize_val_eq]; have := u8_lt b41; scalar_tac))
      obtain ⟨he, hhe, _⟩ := ok_of_spec (UScalar.add_spec (x := 48#usize) (y := x1) (by
        rw [hx1v, U8.cast_Usize_val_eq]; have := u8_lt b41; scalar_tac))
      rw [hb41, bind_ok, lift, bind_ok, hx1, bind_ok, hhe, bind_ok] at hdec
      by_cases hle_e : Slice.len p >= he
      · simp only [hle_e, ↓reduceIte] at hdec
        have h42 : (40#usize : Usize) + 2#usize = ok 42#usize := by
          obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.add_spec (x := 40#usize) (y := 2#usize) (by scalar_tac))
          rw [hv, show v = 42#usize from UScalar.eq_of_val_eq hvv]
        rw [h42, bind_ok] at hdec
        cases ho : ipv6.options fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p 42#usize he ipv6.Carrier.HopByHop 0#usize with
        | ret res => rw [ho, bind_ok] at hdec; cases res with | Ok _ => exact hdec | Err _ => simp at hdec
        | vis _ _ => rw [ho] at hdec; simp at hdec
        | div => rw [ho] at hdec; simp at hdec
      · simp only [hle_e, ↓reduceIte] at hdec; exact hdec
    · simp only [hcand] at hdec; exact hdec
  obtain ⟨pay, hpay, hpayv⟩ := ok_of_spec (Ipv6Walk.payload_length_spec p base h40 hbasev)
  obtain ⟨rem, hrem, hremv⟩ := ok_of_spec (UScalar.sub_spec (x := Slice.len p) (y := 40#usize) (by scalar_tac))
  rw [hpay, bind_ok] at htail_dec; dsimp only at htail_dec; rw [hrem, bind_ok] at htail_dec
  have hnot_lt : ¬ rem < pay := fun hlt => by rw [v6_if_t hlt] at htail_dec; simp at htail_dec
  have hnot_mj : ¬ (((base = 0#usize) && (nh = ipv6.HOP_BY_HOP)) && (pay <= ipv6.PAYLOAD_MAX)) = true := by
    intro hmj; rw [v6_if_f hnot_lt, v6_if_t hmj] at htail_dec
    cases hmj_e : ipv6.missing_jumbo fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p with
    | ret _ => rw [hmj_e, bind_ok] at htail_dec; simp at htail_dec
    | vis _ _ => rw [hmj_e] at htail_dec; simp at htail_dec
    | div => rw [hmj_e] at htail_dec; simp at htail_dec
  rw [v6_if_f hnot_lt, v6_if_f hnot_mj] at htail_dec
  obtain ⟨i15, hi15, hi15v⟩ := ok_of_spec (UScalar.add_spec (x := 40#usize) (y := pay) (by scalar_tac))
  rw [hi15, bind_ok] at htail_dec
  cases hw : ipv6.walk fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p { «end» := i15, payload := pay, base := base } with
  | ret res =>
    rw [hw, bind_ok] at htail_dec
    cases res with
    | Err _ => simp at htail_dec
    | Ok tf =>
      rcases tf with ⟨t1, f1⟩
      obtain ⟨s128, hs128, _⟩ := ok_of_spec (Ipv6Walk.be128_spec p 8#usize (by scalar_tac))
      obtain ⟨d128, hd128, _⟩ := ok_of_spec (Ipv6Walk.be128_spec p 24#usize (by scalar_tac))
      change (do
        let i16 ← ipv6.be128 p 8#usize
        let i17 ← ipv6.be128 p 24#usize
        ok (core.result.Result.Ok ({ «end» := i15, tail := t1, field := f1, source := i16, destination := i17 } : ipv6.Packet))) =
        ok (core.result.Result.Ok h) at htail_dec
      rw [hs128, bind_ok, hd128, bind_ok, ok.injEq, core.result.Result.Ok.injEq] at htail_dec
      subst htail_dec
      have h40_v : (40#usize : Usize).val = 40 := rfl
      have hplen_v : (Slice.len p).val = p.length := rfl
      rw [h40_v] at hi15v hremv; rw [hplen_v] at hremv
      have hpay_le : pay.val ≤ p.length - 40 := by
        by_contra hlt; exact hnot_lt (by show rem.val < pay.val; omega)
      exact ⟨{ «end» := i15, payload := pay, base := base }, rfl, by dsimp only; omega, by dsimp only; omega, hpayv, hbasev, hw⟩
  | vis _ _ => rw [hw] at htail_dec; simp at htail_dec
  | div => rw [hw] at htail_dec; simp at htail_dec

theorem firstHeaderEnd_isSome_eq_chainComplete (cfg : HostConfig) (p : Bytes) (limit : Nat)
    (hfit : limit ≤ p.length)
    (hu : ∀ n, cfg.upperHeader n = if n = 58 then 4 else if n = 17 then 8 else if n = 6 then 20 else 0) :
    ∀ fuel nh pos, pos ≤ limit → limit - pos < fuel →
      (firstHeaderEnd cfg p limit fuel nh pos).isSome =
        chainComplete Ipv6Walk.C nh (Ipv6Walk.seg p pos limit) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; omega
  | succ f ih =>
    intro nh pos hle hf
    rw [firstHeaderEnd, chainComplete, chainHeaderSize.eq_def]
    have hsl : (Ipv6Walk.seg p pos limit).length = limit - pos := Ipv6Walk.seg_length p pos limit hfit
    have hsb : ∀ k, pos + k < limit → byteAt (Ipv6Walk.seg p pos limit) k = byteAt p (pos + k) :=
      fun k hk => by rw [Ipv6Walk.byteAt_seg p pos limit k]; simp [hk]
    rw [v6_if_f (by omega : ¬ pos > limit)]
    by_cases h59 : nh = 59
    · have h59' : nh = nhNoNext := h59
      rw [v6_if_t h59, v6_if_t h59']; rfl
    · have h59' : nh ≠ nhNoNext := h59
      rw [v6_if_f h59, v6_if_f h59']
      by_cases hext : nh = 0 ∨ nh = 43 ∨ nh = 60 ∨ nh = 44 ∨ nh = 51
      · have hext' : nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhFragment ∨ nh = nhAuth := hext
        rw [v6_if_t hext, v6_if_t hext']
        by_cases hl2 : limit < pos + 2
        · have hl2' : (Ipv6Walk.seg p pos limit).length < 2 := by omega
          rw [v6_if_t (Or.inl (by omega : pos + 2 > limit)), v6_if_t hl2']
        · have hl2' : ¬ (Ipv6Walk.seg p pos limit).length < 2 := by omega
          have hb1 := hsb 1 (by omega)
          have hb0 := hsb 0 (by omega); simp only [Nat.add_zero] at hb0
          have hsz_eq : (if nh = 44 then 8 else if nh = 51 then 4 * (byteAt p (pos + 1) + 2) else 8 * (byteAt p (pos + 1) + 1)) =
              extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1) := by
            rw [hb1]; unfold extSize nhFragment nhAuth; split_ifs <;> omega
          rw [v6_if_f hl2', hsz_eq]
          by_cases hfit_s : extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1) ≤ (Ipv6Walk.seg p pos limit).length
          · have hn_ov : ¬ (pos + 2 > limit ∨ pos + extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1) > limit) := by omega
            rw [v6_if_f hn_ov]
            by_cases hah : nh = 51 ∧ (extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1) < 12 ∨ extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1) % 8 ≠ 0)
            · have hah' : nh = nhAuth ∧ (extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1) < 12 ∨ extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1) % 8 ≠ 0) := hah
              rw [v6_if_t hah, v6_if_t hah']
            · have hah' : ¬ (nh = nhAuth ∧ (extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1) < 12 ∨ extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1) % 8 ≠ 0)) := hah
              rw [v6_if_f hah, v6_if_f hah', v6_dif_t hfit_s, Option.isSome_map]
              have hpos_sz := extSize_pos nh (byteAt (Ipv6Walk.seg p pos limit) 1)
              have hdrop : (Ipv6Walk.seg p pos limit).drop (extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1)) =
                  Ipv6Walk.seg p (pos + extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1)) limit :=
                Ipv6Walk.seg_drop p pos limit (extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1))
              rw [hdrop, hb0]
              exact ih (byteAt p pos) (pos + extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1)) (by omega) (by omega)
          · have hov : pos + 2 > limit ∨ pos + extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1) > limit := Or.inr (by omega)
            rw [v6_if_t hov]
            by_cases hah : nh = nhAuth ∧ (extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1) < 12 ∨ extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1) % 8 ≠ 0)
            · rw [v6_if_t hah]
            · rw [v6_if_f hah, v6_dif_f hfit_s]
      · have hext' : ¬ (nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhFragment ∨ nh = nhAuth) := hext
        rw [v6_if_f hext, v6_if_f hext']
        have hseg_sl : slice p pos (limit - pos) = Ipv6Walk.seg p pos limit := by rw [Ipv6Walk.slice_seg]; congr 1; omega
        rw [hseg_sl]
        have hu_eq : upperHeaderSize (protocolConfig6 cfg) nh (Ipv6Walk.seg p pos limit) =
            upperHeaderSize Ipv6Walk.C nh (Ipv6Walk.seg p pos limit) := by
          unfold upperHeaderSize protocolConfig6 Ipv6Walk.C
          split_ifs <;> simp_all
        rw [hu_eq]
        by_cases hle_u : upperHeaderSize Ipv6Walk.C nh (Ipv6Walk.seg p pos limit) ≤ (Ipv6Walk.seg p pos limit).length
        · rw [v6_if_t (by omega : pos + upperHeaderSize Ipv6Walk.C nh (Ipv6Walk.seg p pos limit) ≤ limit), v6_if_t hle_u]; rfl
        · rw [v6_if_f (by omega : ¬ pos + upperHeaderSize Ipv6Walk.C nh (Ipv6Walk.seg p pos limit) ≤ limit), v6_if_f hle_u]

/-- What `ipv6.fragment` ending at the Fragment header at `a` shows about that header. -/
structure FragEndProps (p : Slice U8) (bd : ipv6.Bounds) (a at_f : Usize) : Prop where
  at_eq : at_f = a
  payload_le : bd.payload.val ≤ 65535
  header_fits : a.val + 8 ≤ bd.end.val
  not_atomic : ¬ (be16 (wire p.val) (a.val + 2) / 8 = 0 ∧ ¬ be16 (wire p.val) (a.val + 2) % 2 = 1)
  more_aligned : (be16 (wire p.val) (a.val + 2) % 2 = 1 → (bd.end.val - (a.val + 8)) % 8 = 0)
  reassembled_le : (a.val - 40) + 8 * (be16 (wire p.val) (a.val + 2) / 8) + (bd.end.val - (a.val + 8)) ≤ 65535
  first_chain : (be16 (wire p.val) (a.val + 2) / 8 = 0 →
      byteAt (wire p.val) a.val ≠ nhHopByHop ∧
      chainComplete Ipv6Walk.C (byteAt (wire p.val) a.val) (Ipv6Walk.seg (wire p.val) (a.val + 8) bd.end.val) = true)

theorem frag_end_fragment_props (p : Slice U8) (bd : ipv6.Bounds) (a at_f : Usize)
    (hE : bd.end.val ≤ p.length) (h40 : 40 ≤ a.val) (hle : a.val ≤ bd.end.val)
    (hend : bd.end.val = 40 + bd.payload.val)
    (hg : ipv6.fragment fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd a = ok (.End (.Fragment at_f))) :
    FragEndProps p bd a at_f := by
  unfold ipv6.fragment at hg
  rw [ProtoIp.ipv6_PAYLOAD_MAX_eq] at hg
  by_cases hp : bd.payload > 65535#usize
  · rw [v6_if_t hp] at hg; simp at hg
  rw [v6_if_f hp] at hg
  have hpl_le : bd.payload.val ≤ 65535 := by scalar_tac
  obtain ⟨rem, hrem, hremv⟩ := ok_of_spec (UScalar.sub_spec (x := bd.end) (y := a) hle)
  rw [hrem, bind_ok] at hg
  by_cases hlt8 : rem < 8#usize
  · rw [v6_if_t hlt8] at hg; simp at hg
  rw [v6_if_f hlt8] at hg
  have ha8 : a.val + 8 ≤ bd.end.val := by
    have : ¬ rem.val < 8 := by scalar_tac
    omega
  obtain ⟨nx, hnx, hnxv⟩ := ok_of_spec (Ipv6Walk.idx_spec p a (by omega))
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 2#usize) (by scalar_tac))
  obtain ⟨word, hword, hwordv⟩ := ok_of_spec (Ipv6Walk.be16_spec p i1 (by scalar_tac))
  rw [hi1v] at hwordv
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (U16.div_spec (x := word) (y := 8#u16) (by decide))
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (U16.rem_spec (x := word) (y := 2#u16) (by decide))
  rw [hnx, bind_ok, hi1, bind_ok, hword, bind_ok, hi2, bind_ok, lift, bind_ok, hi3, bind_ok] at hg
  set offU : Usize := UScalar.cast .Usize i2
  have hoff_v : offU.val = be16 (wire p.val) (a.val + 2) / 8 := by
    rw [U16.cast_Usize_val_eq, hi2v, hwordv]; rfl
  have hm_v : i3.val = be16 (wire p.val) (a.val + 2) % 2 := by
    rw [hi3v, hwordv]; rfl
  by_cases h0hbh : ((offU = 0#usize) && (nx = ipv6.HOP_BY_HOP)) = true
  · rw [v6_if_t h0hbh] at hg; simp at hg
  rw [v6_if_f h0hbh] at hg
  by_cases hatom : ((offU = 0#usize) && (¬ (i3 = 1#u16))) = true
  · rw [v6_if_t hatom] at hg
    obtain ⟨a8, ha8_ok, _⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 8#usize) (by scalar_tac))
    rw [ha8_ok, bind_ok] at hg; simp at hg
  rw [v6_if_f hatom] at hg
  have hnatom : ¬ (be16 (wire p.val) (a.val + 2) / 8 = 0 ∧ ¬ be16 (wire p.val) (a.val + 2) % 2 = 1) := by
    rintro ⟨ho0, hnm⟩; apply hatom; simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨UScalar.eq_of_val_eq (by rw [hoff_v]; exact ho0), fun e => hnm (by rw [← hm_v, e]; rfl)⟩
  obtain ⟨lenU, hlenU, hlenUv⟩ := ok_of_spec (UScalar.sub_spec (x := rem) (y := 8#usize) (by scalar_tac))
  obtain ⟨b_m, hb_m, hb_mv⟩ := ok_of_spec (core.num.Usize.is_multiple_of.spec lenU 8#usize)
  rw [hlenU, bind_ok, hb_m, bind_ok] at hg
  by_cases hmis : ((i3 = 1#u16) && (¬ b_m)) = true
  · rw [v6_if_t hmis] at hg; simp at hg
  rw [v6_if_f hmis] at hg
  have hlen_v : lenU.val = bd.end.val - (a.val + 8) := by
    rw [hlenUv.1, hremv.1]; change (bd.end.val - a.val) - 8 = _; omega
  have halign : be16 (wire p.val) (a.val + 2) % 2 = 1 → (bd.end.val - (a.val + 8)) % 8 = 0 := by
    intro hm1
    have hi3_1 : i3 = 1#u16 := UScalar.eq_of_val_eq (by rw [hm_v, hm1]; rfl)
    have hbt : b_m = true := by
      cases hbm : b_m with
      | true => rfl
      | false => exfalso; apply hmis; simp [hi3_1, hbm]
    rw [hbt] at hb_mv
    have : 8 ∣ lenU.val := by simpa [Nat.dvd_iff_mod_eq_zero] using hb_mv.mp rfl
    omega
  obtain ⟨bef, hbef, hbefv⟩ := ok_of_spec (UScalar.sub_spec (x := a) (y := ipv6.HEADER) (by rw [ProtoIp.ipv6_HEADER_eq]; scalar_tac))
  have hbef_v : bef.val = a.val - 40 := by rw [hbefv.1, ProtoIp.ipv6_HEADER_eq]; rfl
  have hoff_lt : offU.val < 8192 := by
    rw [hoff_v]; have : be16 (wire p.val) (a.val + 2) < 65536 := by unfold be16; exact IpLayerWire.beNat_lt _ _ 2
    omega
  obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (Usize.mul_spec (x := 8#usize) (y := offU) (by clear * - hoff_lt; scalar_tac))
  obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (Usize.add_spec (x := bef) (y := i4) (by clear * - hbef_v hpl_le hle hend hoff_lt hi4v; scalar_tac))
  obtain ⟨i6, hi6, hi6v⟩ := ok_of_spec (Usize.add_spec (x := i5) (y := lenU) (by clear * - hbef_v hpl_le hle hend hoff_lt hi4v hi5v hlen_v; scalar_tac))
  rw [hbef, bind_ok, hi4, bind_ok, hi5, bind_ok, hi6, bind_ok] at hg
  by_cases htl : i6 > 65535#usize
  · rw [v6_if_t htl] at hg; simp at hg
  rw [v6_if_f htl] at hg
  have htot_le : (a.val - 40) + 8 * (be16 (wire p.val) (a.val + 2) / 8) + (bd.end.val - (a.val + 8)) ≤ 65535 := by
    have : ¬ i6.val > 65535 := by scalar_tac
    have : i6.val = (a.val - 40) + 8 * (be16 (wire p.val) (a.val + 2) / 8) + (bd.end.val - (a.val + 8)) := by
      rw [hi6v, hi5v, hi4v, hbef_v, hoff_v, hlen_v]; rfl
    omega
  obtain ⟨a8, ha8_ok, ha8v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 8#usize) (by scalar_tac))
  have ha8_eq : a8.val = a.val + 8 := ha8v
  obtain ⟨b1, hb1, hb1v⟩ := ok_of_spec (Ipv6Walk.chain_complete_spec fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes Ipv6Walk.C Ipv6Walk.receiver_represents p nx a8 bd.end (by omega) hE (by scalar_tac))
  have hcc_eq : ipv6.chain_complete fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p nx a8 bd.end = ok b1 := hb1
  rw [ha8_ok, bind_ok, hcc_eq, bind_ok] at hg
  by_cases hinc : ((offU = 0#usize) && (¬ b1)) = true
  · rw [v6_if_t hinc] at hg; simp at hg
  rw [v6_if_f hinc] at hg
  simp only [ok.injEq, ipv6.Step.End.injEq, ipv6.Tail.Fragment.injEq] at hg
  refine
    { at_eq := hg.symm
      payload_le := hpl_le
      header_fits := ha8
      not_atomic := hnatom
      more_aligned := halign
      reassembled_le := htot_le
      first_chain := fun ho0 => ?_ }
  have hoff0 : offU = 0#usize := UScalar.eq_of_val_eq (by rw [hoff_v]; exact ho0)
  have hnh_ne0 : byteAt (wire p.val) a.val ≠ nhHopByHop := by
    intro h0; apply h0hbh; simp only [Bool.and_eq_true, decide_eq_true_eq]
    have hnxv' : nx.val = byteAt (wire p.val) a.val := hnxv
    exact ⟨hoff0, UScalar.eq_of_val_eq (by rw [hnxv', h0, ProtoIp.ipv6_HOP_BY_HOP_eq]; rfl)⟩
  have hb1t : b1 = true := by
    cases hb1' : b1 with
    | true => rfl
    | false => exfalso; apply hinc; simp [hoff0, hb1']
  rw [hb1t, ha8_eq, hnxv] at hb1v
  exact ⟨hnh_ne0, hb1v.symm⟩

theorem ah_never_next (p : Slice U8) (e a : Usize) (hE : e.val ≤ p.length) (hle : a.val ≤ e.val)
    (u : U8) (a' f' : Usize) (h : ipv6.ah p e a = ok (.Next u a' f')) : False := by
  unfold ipv6.ah at h
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.sub_spec (x := e) (y := a) hle)
  rw [hi, bind_ok] at h
  by_cases h12 : i < 12#usize
  · rw [v6_if_t h12] at h; simp at h
  rw [v6_if_f h12] at h
  have ha12 : a.val + 12 ≤ e.val := by
    have : ¬ i.val < 12 := by scalar_tac
    omega
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 1#usize) (by scalar_tac))
  have hi1_eq : i1.val = a.val + 1 := hi1v
  obtain ⟨i2, hi2, _⟩ := ok_of_spec (Slice.index_usize_spec p i1 (by omega))
  obtain ⟨sz, hsz, _⟩ := ok_of_spec (Ipv6Walk.extsize_spec ipv6.AH i2)
  obtain ⟨bm, hbm, _⟩ := ok_of_spec (Ipv6Walk.ahmis_eq ipv6.AH sz)
  rw [hi1, bind_ok, hi2, bind_ok, hsz, bind_ok, hbm, bind_ok] at h
  by_cases hbm_t : bm = true
  · rw [v6_if_t hbm_t] at h; simp at h
  rw [v6_if_f hbm_t] at h
  by_cases hgt : sz > i
  · rw [v6_if_t hgt] at h; simp at h
  rw [v6_if_f hgt] at h
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 4#usize) (by scalar_tac))
  obtain ⟨i4, hi4, _⟩ := ok_of_spec (Ipv6Walk.be32_spec p i3 (by scalar_tac))
  rw [hi3, bind_ok, hi4, bind_ok] at h
  by_cases h0 : i4 = 0#u32 <;> simp [h0] at h

theorem esp_never_next (p : Slice U8) (e a : Usize) (hle : a.val ≤ e.val)
    (u : U8) (a' f' : Usize) (h : ipv6.esp p e a = ok (.Next u a' f')) : False := by
  unfold ipv6.esp at h
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.sub_spec (x := e) (y := a) hle)
  rw [hi, bind_ok] at h
  by_cases h8 : i < 8#usize
  · rw [v6_if_t h8] at h; simp at h
  rw [v6_if_f h8] at h
  have ha8 : a.val + 8 ≤ e.val := by
    have : ¬ i.val < 8 := by scalar_tac
    omega
  obtain ⟨i1, hi1, _⟩ := ok_of_spec (Ipv6Walk.be32_spec p a (by scalar_tac))
  rw [hi1, bind_ok] at h
  by_cases h0 : i1 = 0#u32 <;> simp [h0] at h

theorem step_frag_next_atom_spec (p : Slice U8) (bd : ipv6.Bounds) (a f : Usize) (fst : Bool)
    (hE : bd.end.val ≤ p.length) (h40 : 40 ≤ a.val) (hle : a.val ≤ bd.end.val)
    (hend : bd.end.val = 40 + bd.payload.val) (n' : U8) (a' f' : Usize)
    (hlt : a.val < a'.val) (hle' : a'.val ≤ bd.end.val)
    (hg : ipv6.fragment fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd a = ok (.Next n' a' f')) :
    f' = a ∧ a.val < a'.val ∧ a'.val ≤ bd.end.val ∧
    ((44#u8 : U8).val = nhHopByHop ∨ (44#u8 : U8).val = nhDestination ∨ (44#u8 : U8).val = nhRouting ∨ (44#u8 : U8).val = nhFragment) ∧
    (∃ e_hd, (walkChain Ipv6Walk.C bd.payload.val (44#u8 : U8).val f.val fst a.val
        (Ipv6Walk.seg (wire p.val) a.val bd.end.val) bd.base.val).exts =
      e_hd :: (walkChain Ipv6Walk.C bd.payload.val n'.val f'.val false a'.val
        (Ipv6Walk.seg (wire p.val) a'.val bd.end.val) bd.base.val).exts) ∧
    chainUpperBy true (44#u8 : U8).val a.val (Ipv6Walk.seg (wire p.val) a.val bd.end.val) =
      chainUpperBy true n'.val a'.val (Ipv6Walk.seg (wire p.val) a'.val bd.end.val) := by
  have hE' : bd.end.val ≤ (wire p.val).length := by rw [wire_length]; exact hE
  have hseglen : (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length = bd.end.val - a.val :=
    Ipv6Walk.seg_length _ _ _ hE'
  have hseg_b : ∀ k, a.val + k < bd.end.val → byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) k = byteAt (wire p.val) (a.val + k) :=
    fun k hk => by rw [Ipv6Walk.byteAt_seg _ _ _ _]; simp [hk]
  obtain ⟨hf'eq, _⟩ := frag_next_field p bd a f fst hE hle Ipv6Walk.C n' a' f' hg
  have hf'_u : f' = a := UScalar.eq_of_val_eq hf'eq
  subst f'
  have hatom_vals : bd.payload.val ≤ 65535 ∧ a.val + 8 ≤ bd.end.val ∧ a'.val = a.val + 8 ∧
      n'.val = byteAt (wire p.val) a.val ∧
      be16 (wire p.val) (a.val + 2) / 8 = 0 ∧ ¬ be16 (wire p.val) (a.val + 2) % 2 = 1 ∧
      byteAt (wire p.val) a.val ≠ nhHopByHop := by
    unfold ipv6.fragment at hg; rw [ProtoIp.ipv6_PAYLOAD_MAX_eq] at hg
    by_cases hp : bd.payload > 65535#usize; · rw [v6_if_t hp] at hg; simp at hg
    rw [v6_if_f hp] at hg
    obtain ⟨rem, hrem, hremv⟩ := ok_of_spec (UScalar.sub_spec (x := bd.end) (y := a) hle)
    rw [hrem, bind_ok] at hg
    by_cases hlt8 : rem < 8#usize; · rw [v6_if_t hlt8] at hg; simp at hg
    rw [v6_if_f hlt8] at hg
    have ha8 : a.val + 8 ≤ bd.end.val := by
      have : ¬ rem.val < 8 := by scalar_tac
      omega
    obtain ⟨nx1, hnx1, hnx1v⟩ := ok_of_spec (Ipv6Walk.idx_spec p a (by omega))
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 2#usize) (by scalar_tac))
    obtain ⟨word, hword, hwordv⟩ := ok_of_spec (Ipv6Walk.be16_spec p i1 (by scalar_tac))
    rw [hi1v] at hwordv
    obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (U16.div_spec (x := word) (y := 8#u16) (by decide))
    obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (U16.rem_spec (x := word) (y := 2#u16) (by decide))
    rw [hnx1, bind_ok, hi1, bind_ok, hword, bind_ok, hi2, bind_ok, lift, bind_ok, hi3, bind_ok] at hg
    set offU : Usize := UScalar.cast .Usize i2
    have hoff_v : offU.val = be16 (wire p.val) (a.val + 2) / 8 := by
      rw [U16.cast_Usize_val_eq, hi2v, hwordv]; rfl
    have hm_v : i3.val = be16 (wire p.val) (a.val + 2) % 2 := by
      rw [hi3v, hwordv]; rfl
    by_cases h0hbh : ((offU = 0#usize) && (nx1 = ipv6.HOP_BY_HOP)) = true
    · rw [v6_if_t h0hbh] at hg; simp at hg
    rw [v6_if_f h0hbh] at hg
    by_cases hat : ((offU = 0#usize) && (¬ (i3 = 1#u16))) = true
    · rw [v6_if_t hat] at hg
      obtain ⟨a8, ha8_ok, ha8v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 8#usize) (by scalar_tac))
      rw [ha8_ok, bind_ok, ok.injEq, ipv6.Step.Next.injEq] at hg
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hat
      have hnx1v' : nx1.val = byteAt (wire p.val) a.val := hnx1v
      refine ⟨by scalar_tac, ha8, by rw [← hg.2.1, ha8v]; rfl, by rw [← hg.1, hnx1v'],
        by rw [← hoff_v, hat.1]; rfl, fun h1 => hat.2 (UScalar.eq_of_val_eq (by rw [hm_v, h1]; rfl)),
        fun h0 => h0hbh (by
          have hnx_hbh : nx1 = ipv6.HOP_BY_HOP := UScalar.eq_of_val_eq (by rw [hnx1v', h0, ProtoIp.ipv6_HOP_BY_HOP_eq]; rfl)
          simp [hat.1, hnx_hbh])⟩
    · rw [v6_if_f hat] at hg
      exfalso
      obtain ⟨lenU, hlenU, hlenUv⟩ := ok_of_spec (UScalar.sub_spec (x := rem) (y := 8#usize) (by scalar_tac))
      obtain ⟨bm, hbm, _⟩ := ok_of_spec (core.num.Usize.is_multiple_of.spec lenU 8#usize)
      rw [hlenU, bind_ok, hbm, bind_ok] at hg
      split at hg; · simp at hg
      obtain ⟨bef, hbef, hbefv⟩ := ok_of_spec (UScalar.sub_spec (x := a) (y := ipv6.HEADER) (by rw [ProtoIp.ipv6_HEADER_eq]; scalar_tac))
      have hbef_v : bef.val = a.val - 40 := by rw [hbefv.1, ProtoIp.ipv6_HEADER_eq]; rfl
      have hpl_le : bd.payload.val ≤ 65535 := by scalar_tac
      have hlen_v : lenU.val = bd.end.val - (a.val + 8) := by rw [hlenUv.1, hremv.1]; change (bd.end.val - a.val) - 8 = _; omega
      have hoff_lt : offU.val < 8192 := by rw [hoff_v]; have := IpLayerWire.beNat_lt (wire p.val) (a.val + 2) 2; unfold be16; omega
      obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (Usize.mul_spec (x := 8#usize) (y := offU) (by clear * - hoff_lt; scalar_tac))
      obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (Usize.add_spec (x := bef) (y := i4) (by clear * - hbef_v hle hend hpl_le hoff_lt hi4v; scalar_tac))
      obtain ⟨i6, hi6, _⟩ := ok_of_spec (Usize.add_spec (x := i5) (y := lenU) (by clear * - hbef_v hle hend hpl_le hoff_lt hi4v hi5v hlen_v; scalar_tac))
      rw [hbef, bind_ok, hi4, bind_ok, hi5, bind_ok, hi6, bind_ok] at hg
      split at hg; · simp at hg
      obtain ⟨a8, ha8_ok, ha8v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 8#usize) (by scalar_tac))
      have ha8_eq : a8.val = a.val + 8 := ha8v
      obtain ⟨b1, hb1, _⟩ := ok_of_spec (Ipv6Walk.chain_complete_spec fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes Ipv6Walk.C Ipv6Walk.receiver_represents p nx1 a8 bd.end (by omega) hE (by scalar_tac))
      have hcc_eq : ipv6.chain_complete fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p nx1 a8 bd.end = ok b1 := hb1
      rw [ha8_ok, bind_ok, hcc_eq, bind_ok] at hg; split at hg <;> simp at hg
  obtain ⟨hpl65, ha8, ha'eq, hn'eq, ho0, hnm, hnh0⟩ := hatom_vals
  have hbe2_s : be16 (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 = be16 (wire p.val) (a.val + 2) := by
    rw [Ipv6Walk.be16_eq, Ipv6Walk.be16_eq, hseg_b 2 (by omega), hseg_b 3 (by omega)]
  have hb0_s : byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 0 = n'.val := by
    rw [hseg_b 0 (by omega), Nat.add_zero, hn'eq]
  have hdrop8 : (Ipv6Walk.seg (wire p.val) a.val bd.end.val).drop 8 = Ipv6Walk.seg (wire p.val) a'.val bd.end.val := by
    rw [Ipv6Walk.seg_drop, ha'eq]
  refine ⟨rfl, hlt, hle', Or.inr (Or.inr (Or.inr rfl)), ?_, ?_⟩
  · refine ⟨⟨a.val, .fragment 0 false (BitVec.ofNat 32 (be32 (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 4)), n'.val⟩, ?_⟩
    rw [walkChain.eq_def]
    have h1 : (44#u8 : U8).val = nhFragment := rfl
    rw [h1, v6_if_f (by decide : ¬ nhFragment = nhNoNext),
      v6_if_f (fun h : nhFragment = nhHopByHop ∧ ¬ fst = true => by cases h.1),
      v6_if_f (by decide : ¬ (nhFragment = nhHopByHop ∨ nhFragment = nhDestination ∨ nhFragment = nhRouting)),
      v6_if_t rfl, v6_if_f (by omega : ¬ bd.payload.val > 65535),
      v6_dif_f (by omega : ¬ (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length < 8),
      hbe2_s, hb0_s, v6_if_f (fun h : be16 (wire p.val) (a.val + 2) / 8 = 0 ∧ n'.val = nhHopByHop => hnh0 (hn'eq ▸ h.2)),
      v6_if_t ⟨ho0, hnm⟩, hdrop8, ← ha'eq]
    simp only [ho0, hnm, decide_false]
  · rw [chainUpperBy.eq_def]
    have h1 : (44#u8 : U8).val = nhFragment := rfl
    have hsz8 : extSize nhFragment (byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1) = 8 := rfl
    have hbe2_0 : be16 (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 / 8 = 0 := by rw [hbe2_s]; exact ho0
    rw [h1, v6_if_f (by decide : ¬ (nhFragment = nhNoNext ∨ nhFragment = 50)),
      v6_if_t (by simp : nhFragment = nhHopByHop ∨ nhFragment = nhRouting ∨ nhFragment = nhDestination ∨ nhFragment = nhFragment ∨ nhFragment = nhAuth),
      v6_if_f (by omega : ¬ (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length < 2),
      v6_if_f (fun h : nhFragment = nhFragment ∧ be16 (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 / 8 ≠ 0 => h.2 hbe2_0),
      v6_if_f (fun h : true = false ∧ nhFragment = nhAuth ∧ (extSize nhFragment (byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1) < 12 ∨ extSize nhFragment (byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1) % 8 ≠ 0) => by cases h.1),
      hsz8,
      v6_dif_t (by omega : 8 ≤ (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length),
      hb0_s, hdrop8, ← ha'eq]

end

end IpLayerV6

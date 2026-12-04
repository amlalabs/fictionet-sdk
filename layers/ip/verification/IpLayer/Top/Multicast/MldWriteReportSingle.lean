import IcmpWrite
import IpLayer.Top.Multicast.IgmpDecode

/-! # IPv4 IGMPv2 (RFC 2236) and IPv6 MLDv2 (RFC 3810) verification

This file: `igmp_write_spec`, `mldRecordTypeOf`, `mld_record_type_wire_spec`, `mld_record_type_from_wire_spec`, `mld_decode_report_single_unchecked_spec`, `mld_decode_report_single_rfc`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip fictionet_proto_ip fictionet_codec CodecMeaning FictionetSpec.Ip
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerMulticast
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

theorem igmp_write_spec (out : Slice U8) (msg : igmp.Message) :
    igmp.write out msg ⦃ r =>
      match r.1 with
      | true =>
        igmpHeaderLen ≤ out.length ∧
        r.2.length = out.length ∧
        Igmp2Encodes
          { kind := igmpKindOf msg.kind
            maxRespTime := match msg.kind with | .Query => msg.max_resp_time.bv | _ => 0#8
            group := msg.group.bv }
          (wire (r.2.val.take igmpHeaderLen))
      | false =>
        r.2 = out ∧ out.length < igmpHeaderLen ⦄ := by
  have hav : out.val.length = out.length := rfl
  rcases msg with ⟨kind, max_resp_time, group⟩
  unfold igmp.write
  have kh8 : igmp.HEADER_LEN.val = 8 := by rw [k_igmp_hdr]; rfl
  by_cases hshort : Slice.len out < igmp.HEADER_LEN
  · simp only [hshort, ↓reduceIte, WP.spec_ok]
    exact ⟨trivial, by unfold igmpHeaderLen; scalar_tac⟩
  · have h8 : 8 ≤ out.length := by scalar_tac
    simp only [hshort, ↓reduceIte]
    let mrt : U8 := match kind with | .Query => max_resp_time | _ => 0#u8
    have hpair : (match kind with
        | igmp.Kind.Query => ok (igmp.Kind.Query, max_resp_time)
        | igmp.Kind.V1Report => ok (igmp.Kind.V1Report, 0#u8)
        | igmp.Kind.V2Report => ok (igmp.Kind.V2Report, 0#u8)
        | igmp.Kind.Leave => ok (igmp.Kind.Leave, 0#u8)) ⦃ p => p = (kind, mrt) ⦄ := by
      cases kind <;> simp [mrt]
    apply WP.spec_bind hpair
    rintro ⟨k', m'⟩ hkm
    simp only [Prod.mk.injEq] at hkm
    rw [hkm.1, hkm.2]
    step with igmp_wire_type_spec kind as ⟨wt, hwt⟩
    step as ⟨out1, hout1⟩
    have v1 : out1.val = Ipv4Write.wr out.val 0 [wt] := by
      rw [hout1, Slice.set_val_eq]; exact Ipv4Write.set_wr _ _ _ (by scalar_tac)
    have l1 : out1.length = out.length := by
      show out1.val.length = out.val.length
      rw [v1, Ipv4Write.wr_length _ _ _ (by simp; omega)]
    step as ⟨out2, hout2⟩
    have v2 : out2.val = Ipv4Write.wr out.val 0 [wt, mrt] := by
      rw [hout2, Slice.set_val_eq, v1]
      exact Ipv4Write.set_wr' _ _ _ _ _ (by simp) (by simp; omega)
    have l2 : out2.length = out.length := by
      show out2.val.length = out.val.length
      rw [v2, Ipv4Write.wr_length _ _ _ (by simp; omega)]
    step with igmp_put16_spec out2 2#usize 0#u16
      (by simp only [show (2#usize : Usize).val = 2 from rfl]; omega) as ⟨out3, v3, l3⟩
    have v3' : out3.val = Ipv4Write.wr out.val 0 ([wt, mrt] ++ [0#u8, 0#u8]) := by
      rw [v3, v2, show Wire.beBytes 2 0 = [0#u8, 0#u8] from rfl]
      exact Ipv4Write.wr_wr' _ _ _ _ _ (by simp) (by simp; omega)
    step with igmp_put32_spec out3 4#usize group
      (by simp only [show (4#usize : Usize).val = 4 from rfl]; omega) as ⟨out4, v4, l4⟩
    let base : List U8 := [wt, mrt, 0#u8, 0#u8] ++ Wire.beBytes 4 group.val
    have hbase_len : base.length = 8 := by simp [base, Wire.length_beBytes]
    have v4' : out4.val = base ++ out.val.drop 8 := by
      rw [v4, v3', Ipv4Write.wr_wr' _ _ _ _ _ (by simp) (by simp [Wire.length_beBytes]; omega),
        Ipv4Write.wr_zero]
      have hl : ([wt, mrt] ++ [0#u8, 0#u8] ++ Wire.beBytes 4 group.val).length = 8 := by
        simp [Wire.length_beBytes]
      rw [hl]
      simp [base]
    step as ⟨s, hs, hsl⟩
    have hs_val : s.val = base := by
      have ht : s.val = out4.val.take 8 := by rw [kh8] at hs; simpa [List.slice] using hs
      rw [ht, v4', List.take_left' hbase_len]
    step with CodecMeaning.internet_spec s as ⟨sum, hsum⟩
    rw [hs_val] at hsum
    step with igmp_put16_spec out4 2#usize sum
      (by simp only [show (2#usize : Usize).val = 2 from rfl]; omega) as ⟨out5, v5, l5⟩
    have hbase_zero : Ipv4Write.wr base 2 [0#u8, 0#u8] = base := by
      simp [Ipv4Write.wr, base]
    have hout5_take : out5.val.take 8 = Ipv4Write.wr base 2 (Wire.beBytes 2 sum.val) := by
      rw [v5, v4', wr_append_left base (out.val.drop 8) _ 2 (by simp [hbase_len, Wire.length_beBytes]),
        List.take_left' (by rw [Ipv4Write.wr_length _ _ _ (by simp [hbase_len, Wire.length_beBytes])]; exact hbase_len)]
    have hsum0 : sum.val = Wire.internetChecksum (Ipv4Write.wr base 2 [0#u8, 0#u8]) := by
      rw [hbase_zero]; exact hsum
    have hwc : (wire (out5.val.take 8)) = MulticastWire.withChecksum (wire (out5.val.take 8)) 2 := by
      rw [hout5_take, hsum0]
      exact IcmpChecksum.seal_form base 2 (by omega)
    have htake_len : (wire (out5.val.take 8)).length = 8 := by
      rw [List.length_map, hout5_take, Ipv4Write.wr_length _ _ _ (by simp [hbase_len, Wire.length_beBytes])]
      exact hbase_len
    have hcv : MulticastWire.checksumVerifies (wire (out5.val.take 8)) :=
      IcmpWrite.checksum_verifies_of_withChecksum _ 2 rfl (by omega) hwc
    have hpres : ∀ i, i ≠ 2 → i ≠ 3 →
        byteAt (wire (out5.val.take 8)) i = byteAt (wire base) i := fun i h2 h3 => by
      rw [hout5_take]
      exact IcmpChecksum.byteAt_wr base (Wire.beBytes 2 sum.val) 2 i
        (by simp [hbase_len, Wire.length_beBytes]) (by simp [Wire.length_beBytes]; omega)
    have hb0 : MulticastWire.byteAt (wire (out5.val.take 8)) 0 = (igmpKindOf kind).wireType := by
      change byteAt (wire (out5.val.take 8)) 0 = _
      rw [hpres 0 (by omega) (by omega)]
      simp [base, byteAt, hwt]
    have hb1 : MulticastWire.byteAt (wire (out5.val.take 8)) 1 = mrt.val := by
      change byteAt (wire (out5.val.take 8)) 1 = _
      rw [hpres 1 (by omega) (by omega)]
      simp [base, byteAt]
    have hgrp : MulticastWire.be32 (wire (out5.val.take 8)) 4 = group.val := by
      change beNat (wire (out5.val.take 8)) 4 4 = _
      rw [beNat_congr_byteAt _ (wire base) 4 4 (fun k hk => hpres (4 + k) (by omega) (by omega))]
      have h := IcmpWrite.be32_wire_beBytes group.val (u32_lt group) [wt, mrt, 0#u8, 0#u8] []
      simpa [base, be32] using h
    have hof : Igmp2Kind.ofWireType (MulticastWire.byteAt (wire (out5.val.take 8)) 0) =
        some (igmpKindOf kind) := by
      rw [hb0]
      cases kind <;> rfl
    have hmrt_bv : (if igmpKindOf kind = .query then BitVec.ofNat 8 mrt.val else 0#8) =
        (match kind with | .Query => max_resp_time.bv | _ => 0#8) := by
      cases kind <;> simp [igmpKindOf, mrt, bv8_ofNat_val]
    refine ⟨by unfold igmpHeaderLen; omega, by omega, ?_⟩
    unfold Igmp2Encodes igmpHeaderLen
    refine ⟨htake_len, ⟨by unfold igmpHeaderLen; omega, hcv, by rw [hof]; rfl⟩, ?_, hwc, ?_⟩
    · unfold Igmp2Meaning
      simp only [igmpHeaderLen, htake_len, Nat.lt_irrefl, ↓reduceIte, hof, hb1, hgrp,
        hmrt_bv, bv32_ofNat_val]
      cases kind <;> rfl
    · intro hnq
      rw [hb1]
      cases kind with
      | Query => exact absurd rfl hnq
      | V1Report => simp [mrt]
      | V2Report => simp [mrt]
      | Leave => simp [mrt]

def mldRecordTypeOf : mld.RecordType → Mld2RecordType
  | .ModeIsInclude => .modeIsInclude
  | .ModeIsExclude => .modeIsExclude
  | .ChangeToInclude => .changeToInclude
  | .ChangeToExclude => .changeToExclude
  | .AllowNewSources => .allowNewSources
  | .BlockOldSources => .blockOldSources

private theorem mld_record_type_wire_spec (rt : mld.RecordType) :
    mld.RecordType.wire_type rt ⦃ b => b.val = (mldRecordTypeOf rt).wireType ⦄ := by
  cases rt <;> simp [mld.RecordType.wire_type, mldRecordTypeOf, Mld2RecordType.wireType]

private theorem mld_record_type_from_wire_spec (b : U8) :
    mld.RecordType.from_wire_type b ⦃ o =>
      o.map mldRecordTypeOf = Mld2RecordType.ofWireType b.val ⦄ := by
  unfold mld.RecordType.from_wire_type
  split
  · simp only [WP.spec_ok, Option.map_some, mldRecordTypeOf]; rfl
  · simp only [WP.spec_ok, Option.map_some, mldRecordTypeOf]; rfl
  · simp only [WP.spec_ok, Option.map_some, mldRecordTypeOf]; rfl
  · simp only [WP.spec_ok, Option.map_some, mldRecordTypeOf]; rfl
  · simp only [WP.spec_ok, Option.map_some, mldRecordTypeOf]; rfl
  · simp only [WP.spec_ok, Option.map_some, mldRecordTypeOf]; rfl
  · rename_i h1 h2 h3 h4 h5 h6
    simp only [WP.spec_ok, Option.map_none]
    have hv1 : b.val ≠ 1 := fun e => h1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    have hv2 : b.val ≠ 2 := fun e => h2 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    have hv3 : b.val ≠ 3 := fun e => h3 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    have hv4 : b.val ≠ 4 := fun e => h4 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    have hv5 : b.val ≠ 5 := fun e => h5 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    have hv6 : b.val ≠ 6 := fun e => h6 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    unfold Mld2RecordType.ofWireType
    split <;> simp_all

private theorem mld_decode_report_single_unchecked_spec (p : Slice U8) :
    mld.decode_v2_report_single_unchecked p ⦃ r =>
      match r with
      | .Ok rec =>
        mldReportHeaderLen ≤ (wire p.val).length ∧
        MulticastWire.byteAt (wire p.val) 0 = mldV2ReportType ∧
        MulticastWire.byteAt (wire p.val) 1 = 0 ∧
        Mld2SingleReportMeaning (wire p.val) =
          some { recordType := mldRecordTypeOf rec.record_type,
                 multicastAddress := rec.multicast_address.bv }
      | .Err e =>
        Mld2SingleReportMeaning (wire p.val) = none ∨
        (e = .BadCode ∧ MulticastWire.byteAt (wire p.val) 1 ≠ 0) ⦄ := by
  have hlen : (wire p.val).length = p.length := by simp [Slice.length]
  unfold mld.decode_v2_report_single_unchecked
  rw [k_mld_single_report, k_mld_v2_report_type]
  by_cases hshort : Slice.len p < 28#usize
  · simp only [hshort, ↓reduceIte, WP.spec_ok]
    refine Or.inl ?_
    unfold Mld2SingleReportMeaning
    have hlt' : (wire p.val).length < mldSingleReportLen := by
      unfold mldSingleReportLen mldReportHeaderLen mldRecordHeaderLen; scalar_tac
    simp only [hlt', ↓reduceIte]
  · have h28 : 28 ≤ p.length := by scalar_tac
    simp only [hshort, ↓reduceIte]
    step with Ipv6Write.idx_spec p 0#usize (by scalar_tac) as ⟨b0, hb0⟩
    change b0.val = MulticastWire.byteAt (wire p.val) 0 at hb0
    by_cases ht : b0 != 143#u8
    · simp only [ht, ↓reduceIte, WP.spec_ok]
      refine Or.inl ?_
      have hne : MulticastWire.byteAt (wire p.val) 0 ≠ mldV2ReportType := by
        intro heq
        apply Bool.false_ne_true
        rw [← ht]
        simp [bne_iff_ne, UScalar.eq_of_val_eq (show b0.val = (143#u8 : U8).val by rw [hb0, heq]; rfl)]
      unfold Mld2SingleReportMeaning
      split_ifs <;> simp_all
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]
      have hb0_eq : MulticastWire.byteAt (wire p.val) 0 = mldV2ReportType := by
        simp only [bne_iff_ne, ne_eq, not_not] at ht
        rw [← hb0, ht]; rfl
      step with Ipv6Write.idx_spec p 1#usize (by scalar_tac) as ⟨b1, hb1⟩
      change b1.val = MulticastWire.byteAt (wire p.val) 1 at hb1
      by_cases hc : b1 != 0#u8
      · simp only [hc, ↓reduceIte, WP.spec_ok]
        refine Or.inr ⟨trivial, ?_⟩
        intro heq
        apply Bool.false_ne_true
        rw [← hc]
        simp [bne_iff_ne, UScalar.eq_of_val_eq (show b1.val = (0#u8 : U8).val by rw [hb1, heq]; rfl)]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        have hb1_eq : MulticastWire.byteAt (wire p.val) 1 = 0 := by
          simp only [bne_iff_ne, ne_eq, not_not] at hc
          rw [← hb1, hc]; rfl
        step with mld_be16_spec p 6#usize
          (by simp only [show (6#usize : Usize).val = 6 from rfl]; omega) as ⟨nrec, hnrec⟩
        by_cases hz : nrec = 0#u16
        · simp only [hz, ↓reduceIte, WP.spec_ok]
          refine Or.inl ?_
          have h0 : MulticastWire.be16 (wire p.val) 6 = 0 := by rw [← hnrec, hz]; rfl
          unfold Mld2SingleReportMeaning
          split_ifs <;> simp_all
        · simp only [hz, ↓reduceIte]
          have hnz : MulticastWire.be16 (wire p.val) 6 ≠ 0 := by
            intro h0; exact hz (UScalar.eq_of_val_eq (by rw [hnrec, h0]; rfl))
          step with Ipv6Write.idx_spec p 8#usize (by scalar_tac) as ⟨rtb, hrtb⟩
          change rtb.val = MulticastWire.byteAt (wire p.val) 8 at hrtb
          step with mld_record_type_from_wire_spec rtb as ⟨o, ho⟩
          rw [hrtb] at ho
          cases o with
          | none =>
            simp only [WP.spec_ok]
            refine Or.inl ?_
            unfold Mld2SingleReportMeaning
            split_ifs
            · rfl
            · rfl
            · rfl
            · rw [← ho]; rfl
          | some rt =>
            have hrt : Mld2RecordType.ofWireType (MulticastWire.byteAt (wire p.val) 8) =
                some (mldRecordTypeOf rt) := ho.symm
            step with Ipv6Write.idx_spec p 9#usize (by scalar_tac) as ⟨aux, haux⟩
            change aux.val = MulticastWire.byteAt (wire p.val) 9 at haux
            simp only [lift, bind_ok]
            have haux_u : (UScalar.cast .Usize aux : Usize).val = aux.val := U8.cast_Usize_val_eq aux
            have haux_lt := u8_lt aux
            have h32 : 4294967295 ≤ Usize.max := by scalar_tac
            step as ⟨aux_bytes, haux_b⟩
            have haux_bv : aux_bytes.val = aux.val * 4 := by rw [haux_b, haux_u]
            step with mld_be16_spec p 10#usize
              (by simp only [show (10#usize : Usize).val = 10 from rfl]; omega) as ⟨nsrc, hnsrc⟩
            have hnsrc_u : (UScalar.cast .Usize nsrc : Usize).val = nsrc.val := U16.cast_Usize_val_eq nsrc
            have hnsrc_lt := u16_lt nsrc
            step as ⟨src_bytes, hsrc_b⟩
            have hsrc_bv : src_bytes.val = nsrc.val * 16 := by rw [hsrc_b, hnsrc_u]
            step as ⟨i9, hi9⟩
            have hi9_v : i9.val = 28 + nsrc.val * 16 := by rw [hi9, hsrc_bv]
            step as ⟨rec_end, hrec_end⟩
            have hrec_end_v : rec_end.val = 28 + nsrc.val * 16 + aux.val * 4 := by
              rw [hrec_end, hi9_v, haux_bv]
            by_cases hlt_end : Slice.len p < rec_end
            · simp only [hlt_end, ↓reduceIte, WP.spec_ok]
              refine Or.inl ?_
              have hlt' : (wire p.val).length <
                  mldSingleReportLen + MulticastWire.be16 (wire p.val) 10 * 16 +
                  MulticastWire.byteAt (wire p.val) 9 * 4 := by
                have : p.length < rec_end.val := by scalar_tac
                unfold mldSingleReportLen mldReportHeaderLen mldRecordHeaderLen
                rw [← hnsrc, ← haux]
                omega
              unfold Mld2SingleReportMeaning
              split_ifs <;> simp_all
            · have hge_end : 28 + nsrc.val * 16 + aux.val * 4 ≤ p.length := by scalar_tac
              simp only [hlt_end, ↓reduceIte]
              step with mld_be128_spec p 12#usize
                (by simp only [show (12#usize : Usize).val = 12 from rfl]; omega) as ⟨ma, hma⟩
              refine ⟨by unfold mldReportHeaderLen; omega, hb0_eq, hb1_eq, ?_⟩
              unfold Mld2SingleReportMeaning
              have h1 : ¬ (wire p.val).length < mldSingleReportLen := by
                unfold mldSingleReportLen mldReportHeaderLen mldRecordHeaderLen; omega
              have h2 : ¬ MulticastWire.byteAt (wire p.val) 0 ≠ mldV2ReportType := fun h => h hb0_eq
              have h4 : ¬ (wire p.val).length <
                  mldSingleReportLen + MulticastWire.be16 (wire p.val) 10 * 16 +
                  MulticastWire.byteAt (wire p.val) 9 * 4 := by
                unfold mldSingleReportLen mldReportHeaderLen mldRecordHeaderLen
                rw [← hnsrc, ← haux]
                omega
              simp only [h1, h2, hnz, h4, ↓reduceIte, hrt]
              rw [← hma, bv128_ofNat_val]

/-- RFC 3810 §5.2: `mld.decode_v2_report_single` verifies the ICMPv6
pseudo-header checksum over the entire message and decodes the first Multicast
Address Record against `Mld2ReportValid` and `Mld2SingleReportMeaning` (also
checking that the first Reserved octet is zero). -/
theorem mld_decode_report_single_rfc (src dst : U128) (p : Slice U8) :
    ∃ r, mld.decode_v2_report_single src dst p = ok r ∧
      match r with
      | .Ok rec =>
        Mld2ReportValid src.bv dst.bv (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
        MulticastWire.byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 1 = 0 ∧
        Mld2SingleReportMeaning (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) =
          some {
            recordType := match rec.record_type with
              | .ModeIsInclude => .modeIsInclude
              | .ModeIsExclude => .modeIsExclude
              | .ChangeToInclude => .changeToInclude
              | .ChangeToExclude => .changeToExclude
              | .AllowNewSources => .allowNewSources
              | .BlockOldSources => .blockOldSources
            multicastAddress := rec.multicast_address.bv
          }
      | .Err e =>
        ¬ Mld2ReportValid src.bv dst.bv (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∨
        Mld2SingleReportMeaning (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = none ∨
        (e = .BadCode ∧
          MulticastWire.byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 1 ≠ 0) := by
  have hspec : mld.decode_v2_report_single src dst p ⦃ r =>
      match r with
      | .Ok rec =>
        Mld2ReportValid src.bv dst.bv (wire p.val) ∧
        MulticastWire.byteAt (wire p.val) 1 = 0 ∧
        Mld2SingleReportMeaning (wire p.val) =
          some { recordType := mldRecordTypeOf rec.record_type,
                 multicastAddress := rec.multicast_address.bv }
      | .Err e =>
        ¬ Mld2ReportValid src.bv dst.bv (wire p.val) ∨
        Mld2SingleReportMeaning (wire p.val) = none ∨
        (e = .BadCode ∧ MulticastWire.byteAt (wire p.val) 1 ≠ 0) ⦄ := by
    have hlen : (wire p.val).length = p.length := by simp [Slice.length]
    unfold mld.decode_v2_report_single
    rw [k_mld_single_report]
    by_cases hshort : Slice.len p < 28#usize
    · simp only [hshort, ↓reduceIte, WP.spec_ok]
      refine Or.inr (Or.inl ?_)
      unfold Mld2SingleReportMeaning
      have hlt' : (wire p.val).length < mldSingleReportLen := by
        unfold mldSingleReportLen mldReportHeaderLen mldRecordHeaderLen; scalar_tac
      simp only [hlt', ↓reduceIte]
    · simp only [hshort, ↓reduceIte]
      step with IcmpChecksum.icmp6_checksum src dst p as ⟨cs, hcs⟩
      by_cases hbad : cs != 0#u16
      · simp only [hbad, ↓reduceIte, WP.spec_ok]
        refine Or.inl (fun hv => ?_)
        have hnz : cs.val ≠ 0 := by
          intro h0
          apply Bool.false_ne_true
          rw [← hbad]
          simp [bne_iff_ne, UScalar.eq_of_val_eq (show cs.val = (0#u16 : U16).val by rw [h0]; rfl)]
        exact hnz (hcs.mpr hv.2.1)
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
        have hcv : MulticastWire.icmp6ChecksumVerifies src.bv dst.bv (wire p.val) := by
          apply hcs.mp
          simp only [bne_iff_ne, ne_eq, not_not] at hbad
          rw [hbad]; rfl
        apply WP.spec_mono (mld_decode_report_single_unchecked_spec p)
        intro r hr
        cases r with
        | Ok rec =>
          obtain ⟨h1, h2, h3, h4⟩ := hr
          exact ⟨⟨h1, hcv, h2⟩, h3, h4⟩
        | Err e =>
          rcases hr with hnone | hcode
          · exact Or.inr (Or.inl hnone)
          · exact Or.inr (Or.inr hcode)
  obtain ⟨r, hr, hpost⟩ := ok_of_spec hspec
  refine ⟨r, hr, ?_⟩
  cases r with
  | Ok rec => cases rec.record_type <;> simpa [mldRecordTypeOf] using hpost
  | Err _ => exact hpost

theorem mld_write_report_single_spec (src dst : U128) (record : mld.ReportRecord)
    (out : Slice U8) :
    mld.write_v2_report_single src dst record out ⦃ r =>
      match r.1 with
      | true =>
        mldSingleReportLen ≤ out.length ∧
        r.2.length = out.length ∧
        Mld2SingleReportEncodes src.bv dst.bv
          { recordType := mldRecordTypeOf record.record_type,
            multicastAddress := record.multicast_address.bv }
          (wire (r.2.val.take mldSingleReportLen))
      | false =>
        r.2 = out ∧ out.length < mldSingleReportLen ⦄ := by
  have hav : out.val.length = out.length := rfl
  unfold mld.write_v2_report_single
  have klen28 : mld.SINGLE_REPORT_LEN.val = 28 := by rw [k_mld_single_report]; rfl
  have kty143 : mld.V2_REPORT_TYPE = 143#u8 := k_mld_v2_report_type
  by_cases hshort : Slice.len out < mld.SINGLE_REPORT_LEN
  · simp only [hshort, ↓reduceIte, WP.spec_ok]
    exact ⟨trivial, by unfold mldSingleReportLen mldReportHeaderLen mldRecordHeaderLen; scalar_tac⟩
  · have h28 : 28 ≤ out.length := by scalar_tac
    simp only [hshort, ↓reduceIte]
    step as ⟨o1, ho1⟩
    have v1 : o1.val = Ipv4Write.wr out.val 0 [143#u8] := by
      rw [ho1, Slice.set_val_eq, kty143]; exact Ipv4Write.set_wr _ _ _ (by scalar_tac)
    have l1 : o1.length = out.length := by
      show o1.val.length = out.val.length
      rw [v1, Ipv4Write.wr_length _ _ _ (by simp; omega)]
    step as ⟨o2, ho2⟩
    have v2 : o2.val = Ipv4Write.wr out.val 0 [143#u8, 0#u8] := by
      rw [ho2, Slice.set_val_eq, v1]
      exact Ipv4Write.set_wr' _ _ _ _ _ (by simp) (by simp; omega)
    have l2 : o2.length = out.length := by
      show o2.val.length = out.val.length
      rw [v2, Ipv4Write.wr_length _ _ _ (by simp; omega)]
    step with mld_put16_spec o2 2#usize 0#u16
      (by simp only [show (2#usize : Usize).val = 2 from rfl]; omega) as ⟨o3, v3, l3⟩
    have v3' : o3.val = Ipv4Write.wr out.val 0 [143#u8, 0#u8, 0#u8, 0#u8] := by
      rw [v3, v2, show Wire.beBytes 2 0 = [0#u8, 0#u8] from rfl]
      exact Ipv4Write.wr_wr' _ _ _ _ _ (by simp) (by simp; omega)
    step with mld_put16_spec o3 4#usize 0#u16
      (by simp only [show (4#usize : Usize).val = 4 from rfl]; omega) as ⟨o4, v4, l4⟩
    have v4' : o4.val = Ipv4Write.wr out.val 0 [143#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8] := by
      rw [v4, v3', show Wire.beBytes 2 0 = [0#u8, 0#u8] from rfl]
      exact Ipv4Write.wr_wr' _ _ _ _ _ (by simp) (by simp; omega)
    step with mld_put16_spec o4 6#usize 1#u16
      (by simp only [show (6#usize : Usize).val = 6 from rfl]; omega) as ⟨o5, v5, l5⟩
    have v5' : o5.val = Ipv4Write.wr out.val 0 [143#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8] := by
      rw [v5, v4', show Wire.beBytes 2 1 = [0#u8, 1#u8] from rfl]
      exact Ipv4Write.wr_wr' _ _ _ _ _ (by simp) (by simp; omega)
    step with mld_record_type_wire_spec record.record_type as ⟨wt, hwt⟩
    step as ⟨o6, ho6⟩
    have v6 : o6.val = Ipv4Write.wr out.val 0 [143#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, wt] := by
      rw [ho6, Slice.set_val_eq, v5']
      exact Ipv4Write.set_wr' _ _ _ _ _ (by simp) (by simp; omega)
    have l6 : o6.length = out.length := by
      show o6.val.length = out.val.length
      rw [v6, Ipv4Write.wr_length _ _ _ (by simp; omega)]
    step as ⟨o7, ho7⟩
    have v7 : o7.val =
        Ipv4Write.wr out.val 0 [143#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, wt, 0#u8] := by
      rw [ho7, Slice.set_val_eq, v6]
      exact Ipv4Write.set_wr' _ _ _ _ _ (by simp) (by simp; omega)
    have l7 : o7.length = out.length := by
      show o7.val.length = out.val.length
      rw [v7, Ipv4Write.wr_length _ _ _ (by simp; omega)]
    step with mld_put16_spec o7 10#usize 0#u16
      (by simp only [show (10#usize : Usize).val = 10 from rfl]; omega) as ⟨o8, v8, l8⟩
    have v8' : o8.val = Ipv4Write.wr out.val 0
        [143#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, wt, 0#u8, 0#u8, 0#u8] := by
      rw [v8, v7, show Wire.beBytes 2 0 = [0#u8, 0#u8] from rfl]
      exact Ipv4Write.wr_wr' _ _ _ _ _ (by simp) (by simp; omega)
    step with mld_put128_spec o8 12#usize record.multicast_address
      (by simp only [show (12#usize : Usize).val = 12 from rfl]; omega) as ⟨o9, v9, l9⟩
    let pre12 : List U8 := [143#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, wt, 0#u8, 0#u8, 0#u8]
    let base : List U8 := pre12 ++ Wire.beBytes 16 record.multicast_address.val
    have hpre12_len : pre12.length = 12 := rfl
    have hbase_len : base.length = 28 := by simp [base, hpre12_len, Wire.length_beBytes]
    have v9' : o9.val = base ++ out.val.drop 28 := by
      rw [v9, v8', Ipv4Write.wr_wr' _ _ _ _ _ (by simp) (by simp [Wire.length_beBytes]; omega),
        Ipv4Write.wr_zero]
      simp [base, pre12]
    have l9' : o9.length = out.length := by omega
    step as ⟨s, back, hs, hsl, hback⟩
    have hs_val : s.val = base := by
      have ht : s.val = o9.val.take 28 := by rw [klen28] at hs; simpa [List.slice] using hs
      rw [ht, v9', List.take_left' hbase_len]
    have hs_len : s.length = 28 := by scalar_tac
    apply WP.spec_bind (IcmpChecksum.icmp6_seal src dst s)
    rintro ⟨b, s1⟩ ⟨hl1, _, hok⟩
    dsimp only at hl1 hok
    obtain ⟨hb, hwc, hpres⟩ := hok (by omega : 4 ≤ s.length)
    subst hb
    change ok (true, back s1) ⦃ _ ⦄
    rw [WP.spec_ok]
    dsimp only
    set out10 := back s1
    have hout10_val : out10.val = o9.val.setSlice! 0 s1.val := by
      show (back s1).val = _
      rw [hback]
    have ho9_len : o9.val.length = out.length := l9'
    have hs1_len : s1.val.length = 28 := by show s1.length = 28; omega
    have hout10_len : out10.length = out.length := by
      show out10.val.length = out.val.length
      rw [hout10_val, List.length_setSlice!]; exact ho9_len
    have hout10_take : out10.val.take 28 = s1.val := by
      rw [hout10_val, Ipv4Write.setSlice_wr _ _ _ (by omega), Ipv4Write.wr_zero,
        List.take_left' hs1_len]
    have hpres' : ∀ i, i ≠ 2 → i ≠ 3 → byteAt (wire s1.val) i = byteAt (wire base) i := by
      intro i h2 h3; rw [← hs_val]; exact hpres i h2 h3
    have hcv : MulticastWire.icmp6ChecksumVerifies src.bv dst.bv (wire s1.val) := by
      change Icmp6ChecksumVerifies src.bv dst.bv (wire s1.val)
      unfold Icmp6ChecksumVerifies
      exact IcmpWrite.checksum_verifies_of_withChecksum _ 42 rfl
        (by simp only [List.length_append, List.length_map, pseudoHeader6, natBytes,
              List.length_cons, List.length_nil, List.length_range, hs1_len]; omega) hwc
    have haddr : be128 (wire s1.val) 12 = record.multicast_address.bv.toNat := by
      change beNat (wire s1.val) 12 16 = record.multicast_address.val
      rw [beNat_congr_byteAt _ (wire base) 12 16 (fun k hk => hpres' (12 + k) (by omega) (by omega))]
      have h1 : beNat (wire (pre12 ++ Wire.beBytes 16 record.multicast_address.val)) pre12.length 16 =
          beNat (wire (Wire.beBytes 16 record.multicast_address.val)) 0 16 :=
        Ipv6Write.beNat_append_right pre12 (Wire.beBytes 16 record.multicast_address.val) 16
      rw [show (12 : Nat) = pre12.length from rfl, h1]
      exact Ipv6Write.beNat_wire_beBytes 16 record.multicast_address.val
        (by have := u128_lt record.multicast_address; norm_num; omega)
    refine ⟨by unfold mldSingleReportLen mldReportHeaderLen mldRecordHeaderLen; omega,
      hout10_len, ?_⟩
    have hm_eq : out10.val.take mldSingleReportLen = s1.val := hout10_take
    rw [hm_eq]
    refine ⟨by unfold mldSingleReportLen mldReportHeaderLen mldRecordHeaderLen; simp [hs1_len],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, haddr, hcv, hwc⟩
    · change byteAt (wire s1.val) 0 = mldV2ReportType
      rw [hpres' 0 (by omega) (by omega)]; simp [base, pre12, byteAt, mldV2ReportType]; rfl
    · change byteAt (wire s1.val) 1 = 0
      rw [hpres' 1 (by omega) (by omega)]; simp [base, pre12, byteAt]
    · change be16 (wire s1.val) 4 = 0
      rw [Ipv6Write.be16_eq, hpres' 4 (by omega) (by omega), hpres' 5 (by omega) (by omega)]
      simp [base, pre12, byteAt]
    · change be16 (wire s1.val) 6 = 1
      rw [Ipv6Write.be16_eq, hpres' 6 (by omega) (by omega), hpres' 7 (by omega) (by omega)]
      simp [base, pre12, byteAt]; rfl
    · change byteAt (wire s1.val) 8 = (mldRecordTypeOf record.record_type).wireType
      rw [hpres' 8 (by omega) (by omega)]; simp [base, pre12, byteAt, hwt]
    · change byteAt (wire s1.val) 9 = 0
      rw [hpres' 9 (by omega) (by omega)]; simp [base, pre12, byteAt]
    · change be16 (wire s1.val) 10 = 0
      rw [Ipv6Write.be16_eq, hpres' 10 (by omega) (by omega), hpres' 11 (by omega) (by omega)]
      simp [base, pre12, byteAt]

/-- RFC 3810 §5.2: `mld.write_v2_report_single` writes an exact 28-octet
single-record Version 2 Multicast Listener Report satisfying
`Mld2SingleReportEncodes`, or refuses without modifying `out` when
`out.length < 28`. -/
theorem mld_write_report_single_rfc (src dst : U128) (record : mld.ReportRecord) (out : Slice U8) :
    ∃ r, mld.write_v2_report_single src dst record out = ok r ∧
      match r.1 with
      | true =>
        mldSingleReportLen ≤ out.length ∧
        r.2.length = out.length ∧
        Mld2SingleReportEncodes src.bv dst.bv
          { recordType := match record.record_type with
              | .ModeIsInclude => .modeIsInclude
              | .ModeIsExclude => .modeIsExclude
              | .ChangeToInclude => .changeToInclude
              | .ChangeToExclude => .changeToExclude
              | .AllowNewSources => .allowNewSources
              | .BlockOldSources => .blockOldSources
            multicastAddress := record.multicast_address.bv }
          (List.map (fun x : U8 => UInt8.ofBitVec x.bv) (r.2.val.take mldSingleReportLen))
      | false =>
        r.2 = out ∧ out.length < mldSingleReportLen := by
  rcases record with ⟨record_type, multicast_address⟩
  obtain ⟨r, hr, hpost⟩ := ok_of_spec
    (mld_write_report_single_spec src dst ⟨record_type, multicast_address⟩ out)
  refine ⟨r, hr, ?_⟩
  cases h : r.1 <;> cases record_type <;> simpa [h, mldRecordTypeOf] using hpost

/-- RFC 2236 §2: `igmp.write` produces an 8-octet IGMPv2 wire message
satisfying `Igmp2Encodes` (computing the checksum with the checksum field zeroed
and zeroing Max Response Time for all non-Query messages), or refuses without
modifying `out` when `out.length < 8`. -/
theorem igmp_write_rfc (out : Slice U8) (msg : igmp.Message) :
    ∃ r, igmp.write out msg = ok r ∧
      match r.1 with
      | true =>
        igmpHeaderLen ≤ out.length ∧
        r.2.length = out.length ∧
        Igmp2Encodes
          { kind := match msg.kind with
              | .Query => .query
              | .V1Report => .v1Report
              | .V2Report => .v2Report
              | .Leave => .leave
            maxRespTime := match msg.kind with
              | .Query => msg.max_resp_time.bv
              | _ => 0#8
            group := msg.group.bv }
          (List.map (fun x : U8 => UInt8.ofBitVec x.bv) (r.2.val.take igmpHeaderLen))
      | false =>
        r.2 = out ∧ out.length < igmpHeaderLen := by
  rcases msg with ⟨kind, max_resp_time, group⟩
  obtain ⟨r, hr, hpost⟩ := ok_of_spec (igmp_write_spec out ⟨kind, max_resp_time, group⟩)
  refine ⟨r, hr, ?_⟩
  cases h : r.1 <;> cases kind <;> simpa [h, igmpKindOf] using hpost

/-! ## Part 2. MLDv2 codec (RFC 3810 §5) -/

/-- RFC 3810 §5.1.3: `mld.max_response_delay_ms` computes the exact Maximum
Response Delay in milliseconds from the 16-bit Maximum Response Code. -/
theorem mld_max_response_delay_rfc (code : U16) :
    ∃ r, mld.max_response_delay_ms code = ok r ∧
      r.val = mldMaxResponseDelayMs code.val := by
  have hspec : mld.max_response_delay_ms code ⦃ r => r.val = mldMaxResponseDelayMs code.val ⦄ := by
    unfold mld.max_response_delay_ms
    by_cases hlt : code < 32768#u16
    · have hlt' : code.val < 32768 := by scalar_tac
      simp only [hlt, ↓reduceIte, WP.spec_ok, mldMaxResponseDelayMs, hlt', U16.cast_U32_val_eq]
    · have hge : ¬ code.val < 32768 := by scalar_tac
      simp only [hlt, ↓reduceIte, lift, bind_ok]
      step as ⟨i, hi, _⟩
      have hi_v : i.val = code.val / 4096 := by
        rw [hi, Nat.shiftRight_eq_div_pow]
      set i1 : U16 := i &&& 7#u16
      have hi1_v : i1.val = (code.val / 4096) % 8 := by
        show (i &&& 7#u16).val = _
        rw [UScalar.val_and, show (7#u16 : U16).val = 2 ^ 3 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod, hi_v]
      set exp : U32 := UScalar.cast .U32 i1
      have hexp_v : exp.val = (code.val / 4096) % 8 := by
        show (UScalar.cast .U32 i1).val = _
        rw [U16.cast_U32_val_eq, hi1_v]
      set i2 : U16 := code &&& 4095#u16
      have hi2_v : i2.val = code.val % 4096 := by
        show (code &&& 4095#u16).val = _
        rw [UScalar.val_and, show (4095#u16 : U16).val = 2 ^ 12 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod]
      set mant : U32 := UScalar.cast .U32 i2
      have hmant_v : mant.val = code.val % 4096 := by
        show (UScalar.cast .U32 i2).val = _
        rw [U16.cast_U32_val_eq, hi2_v]
      set i3 : U32 := mant ||| 4096#u32
      have hi3_v : i3.val = code.val % 4096 + 4096 := by
        show (mant ||| 4096#u32).val = _
        rw [UScalar.val_or, Nat.lor_comm, show (4096#u32 : U32).val = 4096 from rfl, hmant_v,
          Ipv4Write.lor_eq_add 4096 (code.val % 4096) 12 (by decide) (by omega)]
        omega
      step as ⟨i4, hi4⟩
      have hi4_v : i4.val = (code.val / 4096) % 8 + 3 := by
        rw [hi4, hexp_v]
      have hi4_lt : i4.val < 32 := by omega
      step with U32.ShiftLeft_spec i3 i4 hi4_lt as ⟨r, hr, _⟩
      have hu32 : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
      have hpow : 2 ^ i4.val ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hmul_lt : i3.val * 2 ^ i4.val < 2 ^ 32 := by
        have : i3.val ≤ 8191 := by omega
        nlinarith
      rw [hr, Nat.shiftLeft_eq, hu32, Nat.mod_eq_of_lt hmul_lt, hi3_v, hi4_v]
      unfold mldMaxResponseDelayMs
      simp only [hge, ↓reduceIte]
  exact ok_of_spec hspec

private theorem mld_decode_query_unchecked_spec (p : Slice U8) :
    mld.decode_query_unchecked p ⦃ r =>
      match r with
      | .Ok q =>
        mldQueryMinLen ≤ (wire p.val).length ∧
        MulticastWire.byteAt (wire p.val) 0 = mldQueryType ∧
        MulticastWire.byteAt (wire p.val) 1 = 0 ∧
        mldQueryMinLen + MulticastWire.be16 (wire p.val) 26 * 16 ≤ (wire p.val).length ∧
        Mld2QueryMeaning (wire p.val) =
          some { maxRespCode := q.max_resp_code.bv,
                 multicastAddress := q.multicast_address.bv,
                 numSources := q.num_sources.bv }
      | .Err e =>
        (wire p.val).length < mldQueryMinLen ∨
        MulticastWire.byteAt (wire p.val) 0 ≠ mldQueryType ∨
        (wire p.val).length < mldQueryMinLen + MulticastWire.be16 (wire p.val) 26 * 16 ∨
        (e = .BadCode ∧ MulticastWire.byteAt (wire p.val) 1 ≠ 0) ⦄ := by
  have hlen : (wire p.val).length = p.length := by simp [Slice.length]
  unfold mld.decode_query_unchecked
  rw [k_mld_query_min, k_mld_query_type]
  by_cases hshort : Slice.len p < 28#usize
  · simp only [hshort, ↓reduceIte, WP.spec_ok]
    exact Or.inl (by unfold mldQueryMinLen; scalar_tac)
  · have h28 : 28 ≤ p.length := by scalar_tac
    simp only [hshort, ↓reduceIte]
    step with Ipv6Write.idx_spec p 0#usize (by scalar_tac) as ⟨b0, hb0⟩
    change b0.val = MulticastWire.byteAt (wire p.val) 0 at hb0
    by_cases ht : b0 != 130#u8
    · simp only [ht, ↓reduceIte, WP.spec_ok]
      refine Or.inr (Or.inl ?_)
      intro heq
      apply Bool.false_ne_true
      rw [← ht]
      simp [bne_iff_ne, UScalar.eq_of_val_eq (show b0.val = (130#u8 : U8).val by rw [hb0, heq]; rfl)]
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]
      have hb0_eq : MulticastWire.byteAt (wire p.val) 0 = mldQueryType := by
        simp only [bne_iff_ne, ne_eq, not_not] at ht
        rw [← hb0, ht]; rfl
      step with Ipv6Write.idx_spec p 1#usize (by scalar_tac) as ⟨b1, hb1⟩
      change b1.val = MulticastWire.byteAt (wire p.val) 1 at hb1
      by_cases hc : b1 != 0#u8
      · simp only [hc, ↓reduceIte, WP.spec_ok]
        refine Or.inr (Or.inr (Or.inr ⟨trivial, ?_⟩))
        intro heq
        apply Bool.false_ne_true
        rw [← hc]
        simp [bne_iff_ne, UScalar.eq_of_val_eq (show b1.val = (0#u8 : U8).val by rw [hb1, heq]; rfl)]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        have hb1_eq : MulticastWire.byteAt (wire p.val) 1 = 0 := by
          simp only [bne_iff_ne, ne_eq, not_not] at hc
          rw [← hb1, hc]; rfl
        step with mld_be16_spec p 26#usize
          (by simp only [show (26#usize : Usize).val = 26 from rfl]; omega) as ⟨ns, hns⟩
        simp only [lift, bind_ok]
        have hns_u : (UScalar.cast .Usize ns : Usize).val = ns.val := U16.cast_Usize_val_eq ns
        have hns_lt := u16_lt ns
        have h32 : 4294967295 ≤ Usize.max := by scalar_tac
        step as ⟨i4, hi4⟩
        have hi4_v : i4.val = ns.val * 16 := by rw [hi4, hns_u]
        step as ⟨needed, hneeded⟩
        have hneeded_v : needed.val = 28 + ns.val * 16 := by rw [hneeded, hi4_v]
        by_cases hlen_lt : Slice.len p < needed
        · simp only [hlen_lt, ↓reduceIte, WP.spec_ok]
          refine Or.inr (Or.inr (Or.inl ?_))
          have : p.length < needed.val := by scalar_tac
          unfold mldQueryMinLen
          rw [← hns]
          omega
        · have hge : 28 + ns.val * 16 ≤ p.length := by scalar_tac
          simp only [hlen_lt, ↓reduceIte]
          step with mld_be16_spec p 4#usize
            (by simp only [show (4#usize : Usize).val = 4 from rfl]; omega) as ⟨mrc, hmrc⟩
          step with mld_be128_spec p 8#usize
            (by simp only [show (8#usize : Usize).val = 8 from rfl]; omega) as ⟨ma, hma⟩
          refine ⟨by unfold mldQueryMinLen; omega, hb0_eq, hb1_eq,
            by unfold mldQueryMinLen; rw [← hns]; omega, ?_⟩
          unfold Mld2QueryMeaning
          have h1 : ¬ (wire p.val).length < mldQueryMinLen := by unfold mldQueryMinLen; omega
          have h2 : ¬ MulticastWire.byteAt (wire p.val) 0 ≠ mldQueryType := fun h => h hb0_eq
          have h3 : ¬ (wire p.val).length < mldQueryMinLen + MulticastWire.be16 (wire p.val) 26 * 16 := by
            unfold mldQueryMinLen; rw [← hns]; omega
          simp only [h1, h2, h3, ↓reduceIte]
          rw [← hmrc, ← hma, ← hns, bv16_ofNat_val, bv128_ofNat_val, bv16_ofNat_val]

/-- RFC 3810 §5.1: `mld.decode_query` accepts a received MLDv2 Multicast
Listener Query with Code = 0 iff `Mld2QueryValid` holds, and decodes it to
`Mld2QueryMeaning` (verifying the ICMPv6 pseudo-header checksum over the entire
message and ignoring additional trailing octets). -/
theorem mld_decode_query_rfc (src dst : U128) (p : Slice U8) :
    ∃ r, mld.decode_query src dst p = ok r ∧
      match r with
      | .Ok q =>
        Mld2QueryValid src.bv dst.bv (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
        MulticastWire.byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 1 = 0 ∧
        Mld2QueryMeaning (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) =
          some {
            maxRespCode := q.max_resp_code.bv
            multicastAddress := q.multicast_address.bv
            numSources := q.num_sources.bv
          }
      | .Err e =>
        ¬ Mld2QueryValid src.bv dst.bv (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∨
        (e = .BadCode ∧
          MulticastWire.byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 1 ≠ 0) := by
  have hspec : mld.decode_query src dst p ⦃ r =>
      match r with
      | .Ok q =>
        Mld2QueryValid src.bv dst.bv (wire p.val) ∧
        MulticastWire.byteAt (wire p.val) 1 = 0 ∧
        Mld2QueryMeaning (wire p.val) =
          some { maxRespCode := q.max_resp_code.bv,
                 multicastAddress := q.multicast_address.bv,
                 numSources := q.num_sources.bv }
      | .Err e =>
        ¬ Mld2QueryValid src.bv dst.bv (wire p.val) ∨
        (e = .BadCode ∧ MulticastWire.byteAt (wire p.val) 1 ≠ 0) ⦄ := by
    have hlen : (wire p.val).length = p.length := by simp [Slice.length]
    unfold mld.decode_query
    rw [k_mld_query_min]
    by_cases hshort : Slice.len p < 28#usize
    · simp only [hshort, ↓reduceIte, WP.spec_ok]
      refine Or.inl (fun hv => ?_)
      have : p.length < 28 := by scalar_tac
      have := hv.1
      unfold mldQueryMinLen at this
      omega
    · simp only [hshort, ↓reduceIte]
      step with IcmpChecksum.icmp6_checksum src dst p as ⟨cs, hcs⟩
      by_cases hbad : cs != 0#u16
      · simp only [hbad, ↓reduceIte, WP.spec_ok]
        refine Or.inl (fun hv => ?_)
        have hnz : cs.val ≠ 0 := by
          intro h0
          apply Bool.false_ne_true
          rw [← hbad]
          simp [bne_iff_ne, UScalar.eq_of_val_eq (show cs.val = (0#u16 : U16).val by rw [h0]; rfl)]
        exact hnz (hcs.mpr hv.2.1)
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
        have hcv : MulticastWire.icmp6ChecksumVerifies src.bv dst.bv (wire p.val) := by
          apply hcs.mp
          simp only [bne_iff_ne, ne_eq, not_not] at hbad
          rw [hbad]; rfl
        apply WP.spec_mono (mld_decode_query_unchecked_spec p)
        intro r hr
        cases r with
        | Ok q =>
          obtain ⟨h1, h2, h3, h4, h5⟩ := hr
          exact ⟨⟨h1, hcv, h2, h4⟩, h3, h5⟩
        | Err e =>
          rcases hr with hlt | hbt | hsrc | hcode
          · exact Or.inl (fun hv => by have := hv.1; omega)
          · exact Or.inl (fun hv => hbt hv.2.2.1)
          · exact Or.inl (fun hv => by have := hv.2.2.2; omega)
          · exact Or.inr hcode
  exact ok_of_spec hspec

/-! ## Part 3. Multicast group & source predicates (RFC 2236 §§2.4, 6; RFC 3810 §§5.2.13, 6) -/

theorem is_reportable_group4_spec (group : U32) :
    multicast.is_reportable_group4 group ⦃ b => b = true ↔ igmpReportableGroup group.bv ⦄ := by
  unfold multicast.is_reportable_group4 igmpReportableGroup MulticastWire.v4IsMulticast
  step as ⟨i, hi, _⟩
  have hiv : i.val = group.val / 2 ^ 28 := by rw [hi, Nat.shiftRight_eq_div_pow]
  simp only [WP.spec_ok, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
  have hbv : group.bv.toNat = group.val := rfl
  rw [hbv]
  constructor
  · rintro ⟨h14, hne⟩
    refine ⟨by rw [← hiv, h14]; rfl, fun heq => hne ?_⟩
    apply UScalar.eq_of_val_eq
    have := congrArg BitVec.toNat heq
    rw [← igmp_all_hosts_bv] at this
    exact this
  · rintro ⟨h14, hne⟩
    refine ⟨UScalar.eq_of_val_eq (by rw [hiv, h14]; rfl), fun heq => hne ?_⟩
    rw [heq, igmp_all_hosts_bv]

/-- RFC 2236 §§2.4, 6: `multicast.is_reportable_group4` returns `true` iff
`group` satisfies `igmpReportableGroup` (Class D multicast `224.0.0.0/4`,
excluding all-systems `224.0.0.1`). -/
theorem is_reportable_group4_rfc (group : U32) :
    ∃ b, multicast.is_reportable_group4 group = ok b ∧
      (b = true ↔ igmpReportableGroup group.bv) :=
  ok_of_spec (is_reportable_group4_spec group)

theorem is_reportable_group6_spec (group : U128) :
    multicast.is_reportable_group6 group ⦃ b => b = true ↔ mldReportableGroup group.bv ⦄ := by
  unfold multicast.is_reportable_group6 mldReportableGroup
    MulticastWire.v6IsMulticast MulticastWire.v6MulticastScope
  step as ⟨i, hi, _⟩
  step as ⟨i1, hi1, _⟩
  simp only [lift, bind_ok, WP.spec_ok, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
  have hiv : i.val = group.val / 2 ^ 120 := by rw [hi, Nat.shiftRight_eq_div_pow]
  have hi1v : i1.val = group.val / 2 ^ 112 := by rw [hi1, Nat.shiftRight_eq_div_pow]
  set scope : U8 := UScalar.cast .U8 i1 &&& 15#u8
  have hscope : scope.val = (group.val / 2 ^ 112) % 16 := by
    show (UScalar.cast .U8 i1 &&& 15#u8).val = _
    rw [UScalar.val_and, show (15#u8 : U8).val = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, UScalar.cast_val_eq,
      show 2 ^ UScalarTy.U8.numBits = 256 from rfl, hi1v]
    omega
  have hbv : group.bv.toNat = group.val := rfl
  rw [hbv]
  constructor
  · rintro ⟨⟨h255, hsc⟩, hne⟩
    refine ⟨by rw [← hiv, h255]; rfl, fun heq => hne ?_, ?_⟩
    · apply UScalar.eq_of_val_eq
      have := congrArg BitVec.toNat heq
      rw [← mld_all_nodes_bv] at this
      exact this
    · have : 2 ≤ scope.val := by scalar_tac
      omega
  · rintro ⟨h255, hne, hsc⟩
    refine ⟨⟨UScalar.eq_of_val_eq (by rw [hiv, h255]; rfl), by scalar_tac⟩, fun heq => hne ?_⟩
    rw [heq, mld_all_nodes_bv]

/-- RFC 3810 §6: `multicast.is_reportable_group6` returns `true` iff `group`
satisfies `mldReportableGroup` (multicast `ff00::/8`, scope ≥ 2, excluding
link-local all-nodes `ff02::1`). -/
theorem is_reportable_group6_rfc (group : U128) :
    ∃ b, multicast.is_reportable_group6 group = ok b ∧
      (b = true ↔ mldReportableGroup group.bv) :=
  ok_of_spec (is_reportable_group6_spec group)

private theorem is_link_local6_spec (addr : U128) :
    multicast.is_link_local6 addr ⦃ b => b = true ↔ MulticastWire.v6IsLinkLocal addr.bv.toNat = true ⦄ := by
  unfold multicast.is_link_local6 MulticastWire.v6IsLinkLocal
  step as ⟨i, hi, _⟩
  have hiv : i.val = addr.val / 2 ^ 118 := by rw [hi, Nat.shiftRight_eq_div_pow]
  simp only [WP.spec_ok, decide_eq_true_eq]
  have hbv : addr.bv.toNat = addr.val := rfl
  rw [hbv]
  constructor
  · intro h; rw [← hiv, h]; rfl
  · intro h; exact UScalar.eq_of_val_eq (by rw [hiv, h]; rfl)

theorem valid_mld_report_source_spec (src : U128) :
    multicast.valid_mld_report_source src ⦃ b => b = true ↔ mldValidReportSource src.bv ⦄ := by
  unfold multicast.valid_mld_report_source mldValidReportSource
  step with is_link_local6_spec src as ⟨b, hb⟩
  simp only [WP.spec_ok, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h0 | hll)
    · exact Or.inr (by rw [h0]; rfl)
    · exact Or.inl (hb.mp hll)
  · rintro (hll | h0)
    · exact Or.inr (hb.mpr hll)
    · exact Or.inl (UScalar.eq_of_val_eq (congrArg BitVec.toNat h0))

/-- RFC 3810 §5.2.13: `multicast.valid_mld_report_source` returns `true` iff
`src` satisfies `mldValidReportSource` (link-local `fe80::/10` or unspecified `::`). -/
theorem valid_mld_report_source_rfc (src : U128) :
    ∃ b, multicast.valid_mld_report_source src = ok b ∧
      (b = true ↔ mldValidReportSource src.bv) :=
  ok_of_spec (valid_mld_report_source_spec src)

/-! ## Part 4. Multicast membership tables (RFC 2236 §§3, 6; RFC 3810 §§3, 6) -/

theorem mem_take_of_le {α : Type} (l : List α) (m n : Nat) (x : α)
    (hle : m ≤ n) (hx : x ∈ l.take m) : x ∈ l.take n := by
  rw [List.mem_iff_getElem] at hx ⊢
  obtain ⟨k, hk, hget⟩ := hx
  have hkm : k < m := by simp at hk; omega
  have hkl : k < l.length := by simp at hk; omega
  refine ⟨k, by simp; omega, ?_⟩
  simpa [List.getElem_take] using hget

end IpLayerMulticast

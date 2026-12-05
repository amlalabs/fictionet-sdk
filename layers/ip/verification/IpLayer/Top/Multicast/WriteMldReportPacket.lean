import IpLayer.Top.Multicast.WriteIgmpReportPacket
import IpLayer.Lemmas.SpecFields.Ipv6Codec

/-! # IPv4 IGMPv2 (RFC 2236) and IPv6 MLDv2 (RFC 3810) verification

This file: `write_igmp_leave_packet_rfc`, `write_mld_report_packet_rfc`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip fictionet_proto_ip fictionet_codec CodecMeaning FictionetSpec.Ip
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerMulticast
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-- RFC 2236 §§2, 3, 6 (`Igmp2LeaveMessage`):
`multicast.write_igmp_leave_packet` writes a complete 28-octet IPv4-encapsulated
IGMPv2 Leave Group message (TTL 1, protocol 2, destination `224.0.0.2`, encoded
Leave payload naming `group`) whenever `group` is reportable and `out.length ≥ 28`,
and otherwise returns `none` leaving `out` unchanged. -/
theorem write_igmp_leave_packet_rfc (src group : U32) (out : Slice U8) :
    ∃ r, multicast.write_igmp_leave_packet src group out = ok r ∧
      match r.1 with
      | some n =>
        igmpReportableGroup group.bv ∧
        n.val = 28 ∧ n.val ≤ out.length ∧ r.2.length = out.length ∧
        ∃ d, Ipv4Encodes d (List.map (fun x : U8 => UInt8.ofBitVec x.bv) (r.2.val.take n.val)) ∧
          d.header.src = src.bv ∧
          Igmp2LeaveMessage group.bv d.header.dst d.header.ttl.toNat d.header.protocol.toNat d.payload
      | none =>
        r.2 = out ∧ (¬ igmpReportableGroup group.bv ∨ out.length < 28) := by
  have hspec : multicast.write_igmp_leave_packet src group out ⦃ r =>
      match r.1 with
      | some n =>
        igmpReportableGroup group.bv ∧
        n.val = 28 ∧ n.val ≤ out.length ∧ r.2.length = out.length ∧
        ∃ d, Ipv4Encodes d (wire (r.2.val.take n.val)) ∧
          d.header.src = src.bv ∧
          Igmp2LeaveMessage group.bv d.header.dst d.header.ttl.toNat d.header.protocol.toNat d.payload
      | none =>
        r.2 = out ∧ (¬ igmpReportableGroup group.bv ∨ out.length < 28) ⦄ := by
    have hav : out.val.length = out.length := rfl
    unfold multicast.write_igmp_leave_packet
    step with is_reportable_group4_spec group as ⟨brep, hbrep⟩
    cases brep with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨trivial, Or.inl (fun h => by cases hbrep.mpr h)⟩
    | true =>
      have hrep : igmpReportableGroup group.bv := hbrep.mp rfl
      simp only [↓reduceIte]
      have h20 : ipv4.HEADER_MIN.val = 20 := by rw [k_ipv4_hdr_min]; rfl
      obtain ⟨i1, hi1_ok, hi1⟩ := ok_of_spec
        (show multicast.IGMP_PACKET_LEN ⦃ x => x = 28#usize ⦄ by rw [k_igmp_pkt_len, WP.spec_ok])
      rw [hi1_ok, bind_ok]
      have hi1_v : i1.val = 28 := by rw [hi1]; rfl
      by_cases hshort : Slice.len out < i1
      · simp only [hshort, ↓reduceIte, WP.spec_ok]
        exact ⟨trivial, Or.inr (by scalar_tac)⟩
      · have hout28 : 28 ≤ out.length := by scalar_tac
        simp only [hshort, ↓reduceIte]
        step as ⟨s, back, hs, hsl, hback⟩
        have hs8 : s.length = 8 := by scalar_tac
        step with igmp_write_spec s { kind := .Leave, max_resp_time := 0#u8, group := group }
          as ⟨b1, s1, hwr1⟩
        cases b1 with
        | false =>
          have := hwr1.2
          unfold igmpHeaderLen at this
          omega
        | true =>
          obtain ⟨_, hs1_len, henc_igmp⟩ := hwr1
          have hs1_len8 : s1.length = 8 := by omega
          have hs1_take : s1.val.take igmpHeaderLen = s1.val :=
            List.take_of_length_le (by show s1.length ≤ igmpHeaderLen; unfold igmpHeaderLen; omega)
          simp only [↓reduceIte]
          rw [hs1_take] at henc_igmp
          set out1 := back s1
          have hout1_val : out1.val = out.val.setSlice! 20 s1.val := by
            show (back s1).val = _
            rw [hback, Slice.setSlice!_val, h20]
          have hout1_len : out1.length = out.length := by
            show out1.val.length = out.val.length
            rw [hout1_val, List.length_setSlice!]
          step as ⟨s2, back1, hs2, hs2l, hback1⟩
          have hs2_val : s2.val = out1.val.take 28 := by rw [hi1_v] at hs2; simpa [List.slice] using hs2
          have hs2_len : s2.length = 28 := by scalar_tac
          have hs2_drop : s2.val.drop 20 = s1.val := by
            rw [hs2_val, hout1_val]
            have hs1v : s1.val.length = 8 := hs1_len8
            rw [Ipv4Write.setSlice_wr _ _ _ (by rw [hav, hs1v]; omega)]
            unfold Ipv4Write.wr
            have h1 : (out.val.take 20).length = 20 := by rw [List.length_take, hav]; omega
            rw [List.take_append_of_le_length (by rw [List.length_append, h1, hs1v]),
              List.take_of_length_le (by rw [List.length_append, h1, hs1v]),
              List.drop_left' h1]
          step with Ipv4Write.ipv4_header_write s2
            { tos := 0#u8, identification := 0#u16, dont_fragment := true,
              ttl := 1#u8, protocol := igmp.PROTOCOL, source := src, destination := igmp.ALL_ROUTERS }
            as ⟨b2, s3, hwr2⟩
          cases b2 with
          | false => exact absurd ⟨by omega, by omega⟩ hwr2.2
          | true =>
            obtain ⟨d, hde⟩ := Ipv4Write.HeaderWritten.of (out := s2) (out' := s3)
              (o := { tos := 0#u8, identification := 0#u16, dont_fragment := true,
                      ttl := 1#u8, protocol := igmp.PROTOCOL, source := src, destination := igmp.ALL_ROUTERS }) hwr2
            have hs3_len := hde.length_eq
            have hd_enc := hde.encodes; have hd_ttl := hde.ttl_eq; have hd_proto := hde.protocol_eq
            have hd_src := hde.src_eq; have hd_dst := hde.dst_eq; have hd_pay := hde.payload_eq
            simp only [↓reduceIte, WP.spec_ok]
            set out2 := back1 s3
            have hout2_val : out2.val = out1.val.setSlice! 0 s3.val := by
              show (back1 s3).val = _
              rw [hback1]
            have hav1 : out1.val.length = out1.length := rfl
            have hs3v : s3.val.length = 28 := by show s3.length = 28; omega
            have hout2_len : out2.length = out.length := by
              show out2.val.length = out.val.length
              rw [hout2_val, List.length_setSlice!]; exact hout1_len
            have hout2_take : out2.val.take 28 = s3.val := by
              rw [hout2_val, Ipv4Write.setSlice_wr _ _ _ (by rw [hav1, hs3v]; omega),
                Ipv4Write.wr_zero, List.take_left' hs3v]
            have hd_pay' : d.payload = wire s1.val := by
              rw [hd_pay, ← List.map_drop, hs2_drop]
            have hd_src' : d.header.src = src.bv := BitVec.eq_of_toNat_eq hd_src
            have hd_dst' : d.header.dst = igmpAllRouters := by
              rw [← igmp_all_routers_bv]
              exact BitVec.eq_of_toNat_eq hd_dst
            have hd_ttl' : d.header.ttl.toNat = 1 := hd_ttl
            have hd_proto' : d.header.protocol.toNat = igmpProtocol := by
              rw [hd_proto, k_igmp_proto]; rfl
            have henc_pay : Igmp2Encodes { kind := .leave, maxRespTime := 0#8, group := group.bv }
                d.payload := by
              rw [hd_pay']; simpa [igmpKindOf] using henc_igmp
            refine ⟨hrep, hi1_v, by omega, hout2_len, d, ?_, hd_src',
              ⟨hrep, hd_dst', hd_ttl', hd_proto', henc_pay⟩⟩
            rw [hi1_v, hout2_take]
            exact hd_enc
  exact ok_of_spec hspec

/-- RFC 3810 §§3, 5, 5.2.13, 5.2.14, 6.1, 6.3 (`Mld2JoinReport`,
`Mld2LeaveReport`, `Mld2QueryResponse`): `multicast.write_mld_report_packet`
writes a complete 68-octet IPv6-encapsulated MLDv2 Version 2 Report (Hop Limit 1,
Next Header 58, destination `ff02::16`, valid Report source, single-record MLDv2
payload) whenever `group` is reportable, `src` is a valid Report source, and
`out.length ≥ 68`, and otherwise returns `none` leaving `out` unchanged. -/
theorem write_mld_report_packet_rfc (cfg : Ipv6Config) (src group : U128)
    (record_type : mld.RecordType) (out : Slice U8) :
    ∃ r, multicast.write_mld_report_packet src group record_type out = ok r ∧
      match r.1 with
      | some n =>
        mldReportableGroup group.bv ∧
        mldValidReportSource src.bv ∧
        n.val = 68 ∧ n.val ≤ out.length ∧ r.2.length = out.length ∧
        ∃ p, Ipv6Encodes cfg p (List.map (fun x : U8 => UInt8.ofBitVec x.bv) (r.2.val.take n.val)) ∧
          p.header.src = src.bv ∧
          p.header.dst = mldAllMldv2Routers ∧
          p.header.hopLimit.toNat = 1 ∧
          p.header.nextHeader.toNat = MulticastWire.nhIcmpv6 ∧
          Mld2SingleReportEncodes p.header.src p.header.dst
            { recordType := match record_type with
                | .ModeIsInclude => .modeIsInclude
                | .ModeIsExclude => .modeIsExclude
                | .ChangeToInclude => .changeToInclude
                | .ChangeToExclude => .changeToExclude
                | .AllowNewSources => .allowNewSources
                | .BlockOldSources => .blockOldSources
              multicastAddress := group.bv } p.body ∧
          (record_type = .ChangeToExclude →
            Mld2JoinReport p.header.src p.header.dst group.bv
              p.header.hopLimit.toNat p.header.nextHeader.toNat p.body) ∧
          (record_type = .ChangeToInclude →
            Mld2LeaveReport p.header.src p.header.dst group.bv
              p.header.hopLimit.toNat p.header.nextHeader.toNat p.body) ∧
          (record_type = .ModeIsExclude →
            ∀ (joined : BitVec 128 → Prop) (qSrc : BitVec 128) (qHopLimit : Nat) (q : Mld2Query),
              MulticastWire.v6IsLinkLocal qSrc.toNat = true → qHopLimit = 1 → joined group.bv →
              ((q.multicastAddress = 0#128 ∧ q.numSources = 0#16) ∨ q.multicastAddress = group.bv) →
              Mld2QueryResponse joined qSrc qHopLimit q p.header.src p.header.dst group.bv
                p.header.hopLimit.toNat p.header.nextHeader.toNat p.body)
      | none =>
        r.2 = out ∧
        (¬ mldReportableGroup group.bv ∨ ¬ mldValidReportSource src.bv ∨ out.length < 68) := by
  have hspec : multicast.write_mld_report_packet src group record_type out ⦃ r =>
      match r.1 with
      | some n =>
        mldReportableGroup group.bv ∧
        mldValidReportSource src.bv ∧
        n.val = 68 ∧ n.val ≤ out.length ∧ r.2.length = out.length ∧
        ∃ p, Ipv6Encodes cfg p (wire (r.2.val.take n.val)) ∧
          p.header.src = src.bv ∧
          p.header.dst = mldAllMldv2Routers ∧
          p.header.hopLimit.toNat = 1 ∧
          p.header.nextHeader.toNat = MulticastWire.nhIcmpv6 ∧
          Mld2SingleReportEncodes p.header.src p.header.dst
            { recordType := mldRecordTypeOf record_type, multicastAddress := group.bv } p.body ∧
          (record_type = .ChangeToExclude →
            Mld2JoinReport p.header.src p.header.dst group.bv
              p.header.hopLimit.toNat p.header.nextHeader.toNat p.body) ∧
          (record_type = .ChangeToInclude →
            Mld2LeaveReport p.header.src p.header.dst group.bv
              p.header.hopLimit.toNat p.header.nextHeader.toNat p.body) ∧
          (record_type = .ModeIsExclude →
            ∀ (joined : BitVec 128 → Prop) (qSrc : BitVec 128) (qHopLimit : Nat) (q : Mld2Query),
              MulticastWire.v6IsLinkLocal qSrc.toNat = true → qHopLimit = 1 → joined group.bv →
              ((q.multicastAddress = 0#128 ∧ q.numSources = 0#16) ∨ q.multicastAddress = group.bv) →
              Mld2QueryResponse joined qSrc qHopLimit q p.header.src p.header.dst group.bv
                p.header.hopLimit.toNat p.header.nextHeader.toNat p.body)
      | none =>
        r.2 = out ∧
        (¬ mldReportableGroup group.bv ∨ ¬ mldValidReportSource src.bv ∨ out.length < 68) ⦄ := by
    have hav : out.val.length = out.length := rfl
    unfold multicast.write_mld_report_packet
    step with is_reportable_group6_spec group as ⟨brep, hbrep⟩
    cases brep with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨trivial, Or.inl (fun h => by cases hbrep.mpr h)⟩
    | true =>
      have hrep : mldReportableGroup group.bv := hbrep.mp rfl
      simp only [↓reduceIte]
      step with valid_mld_report_source_spec src as ⟨bsrc, hbsrc⟩
      cases bsrc with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        exact ⟨trivial, Or.inr (Or.inl (fun h => by cases hbsrc.mpr h))⟩
      | true =>
        have hsrc : mldValidReportSource src.bv := hbsrc.mp rfl
        simp only [↓reduceIte]
        have h40 : ipv6.HEADER.val = 40 := by rw [k_ipv6_hdr]; rfl
        obtain ⟨i1, hi1_ok, hi1⟩ := ok_of_spec
          (show multicast.MLD_REPORT_PACKET_LEN ⦃ x => x = 68#usize ⦄ by rw [k_mld_pkt_len, WP.spec_ok])
        rw [hi1_ok, bind_ok]
        have hi1_v : i1.val = 68 := by rw [hi1]; rfl
        by_cases hshort : Slice.len out < i1
        · simp only [hshort, ↓reduceIte, WP.spec_ok]
          exact ⟨trivial, Or.inr (Or.inr (by scalar_tac))⟩
        · have hout68 : 68 ≤ out.length := by scalar_tac
          simp only [hshort, ↓reduceIte]
          step as ⟨s, back, hs, hsl, hback⟩
          have hs28 : s.length = 28 := by scalar_tac
          step with mld_write_report_single_spec src mld.ALL_MLDV2_ROUTERS
            { record_type := record_type, multicast_address := group } s
            as ⟨b2, s1, hwr1⟩
          cases b2 with
          | false =>
            have := hwr1.2
            unfold mldSingleReportLen mldReportHeaderLen mldRecordHeaderLen at this
            omega
          | true =>
            obtain ⟨_, hs1_len, henc_mld⟩ := hwr1
            have hs1_len28 : s1.length = 28 := by omega
            have hs1_take : s1.val.take mldSingleReportLen = s1.val :=
              List.take_of_length_le (by show s1.length ≤ mldSingleReportLen; unfold mldSingleReportLen mldReportHeaderLen mldRecordHeaderLen; omega)
            simp only [↓reduceIte]
            rw [hs1_take] at henc_mld
            set out1 := back s1
            have hout1_val : out1.val = out.val.setSlice! 40 s1.val := by
              show (back s1).val = _
              rw [hback, Slice.setSlice!_val, h40]
            have hout1_len : out1.length = out.length := by
              show out1.val.length = out.val.length
              rw [hout1_val, List.length_setSlice!]
            step as ⟨s2, back1, hs2, hs2l, hback1⟩
            have hs2_val : s2.val = out1.val.take 68 := by rw [hi1_v] at hs2; simpa [List.slice] using hs2
            have hs2_len : s2.length = 68 := by scalar_tac
            have hs2_drop : s2.val.drop 40 = s1.val := by
              rw [hs2_val, hout1_val]
              have hs1v : s1.val.length = 28 := hs1_len28
              rw [Ipv4Write.setSlice_wr _ _ _ (by rw [hav, hs1v]; omega)]
              unfold Ipv4Write.wr
              have h1 : (out.val.take 40).length = 40 := by rw [List.length_take, hav]; omega
              rw [List.take_append_of_le_length (by rw [List.length_append, h1, hs1v]),
                List.take_of_length_le (by rw [List.length_append, h1, hs1v]),
                List.drop_left' h1]
            step with Ipv6Write.ipv6_header_write cfg s2
              { traffic_class := 0#u8, flow_label := 0#u32, next_header := ipv6.ICMPV6,
                hop_limit := 1#u8, source := src, destination := mld.ALL_MLDV2_ROUTERS }
              as ⟨b3, s3, hwr2⟩
            cases b3 with
            | false =>
              exact absurd ⟨by omega, by omega, by scalar_tac⟩ hwr2.2
            | true =>
              have hw := IpLayerWire.Ipv6HeaderWritten.of (cfg := cfg) (out := s2) (out' := s3)
                (h := { traffic_class := 0#u8, flow_label := 0#u32, next_header := ipv6.ICMPV6,
                        hop_limit := 1#u8, source := src, destination := mld.ALL_MLDV2_ROUTERS }) hwr2
              have hs3_len := hw.out_length
              obtain ⟨p, hpe⟩ :=
                hw.encoded
                  (Or.inl (by rw [k_ipv6_icmpv6]; rfl))
                  (by rw [k_ipv6_icmpv6]; dsimp only; decide)
                  (by rw [k_ipv6_icmpv6]; dsimp only; decide)
                  (by rw [k_ipv6_icmpv6]; dsimp only; decide)
                  (by rw [k_ipv6_icmpv6]; dsimp only; decide)
                  (by rw [k_ipv6_icmpv6]; dsimp only; decide)
                  (by rw [k_ipv6_icmpv6]; dsimp only; decide)
                  (by rw [k_ipv6_icmpv6]; dsimp only; decide)
                  (by rw [k_ipv6_icmpv6]; dsimp only; decide)
              have hp_enc := hpe.encodes; have hp_nh := hpe.next_header_eq; have hp_hl := hpe.hop_limit_eq
              have hp_src := hpe.src_eq; have hp_dst := hpe.dst_eq; have hp_body := hpe.body_eq
              simp only [↓reduceIte, WP.spec_ok]
              set out2 := back1 s3
              have hout2_val : out2.val = out1.val.setSlice! 0 s3.val := by
                show (back1 s3).val = _
                rw [hback1]
              have hav1 : out1.val.length = out1.length := rfl
              have hs3v : s3.val.length = 68 := by show s3.length = 68; omega
              have hout2_len : out2.length = out.length := by
                show out2.val.length = out.val.length
                rw [hout2_val, List.length_setSlice!]; exact hout1_len
              have hout2_take : out2.val.take 68 = s3.val := by
                rw [hout2_val, Ipv4Write.setSlice_wr _ _ _ (by rw [hav1, hs3v]; omega),
                  Ipv4Write.wr_zero, List.take_left' hs3v]
              have hp_body' : p.body = wire s1.val := by
                rw [hp_body, ← List.map_drop, hs2_drop]
              have hp_src' : p.header.src = src.bv := BitVec.eq_of_toNat_eq hp_src
              have hp_dst' : p.header.dst = mldAllMldv2Routers := by
                rw [← mld_all_routers_bv]
                exact BitVec.eq_of_toNat_eq hp_dst
              have hp_hl' : p.header.hopLimit.toNat = 1 := hp_hl
              have hp_nh' : p.header.nextHeader.toNat = MulticastWire.nhIcmpv6 := by
                rw [hp_nh, k_ipv6_icmpv6]; rfl
              have henc_body : Mld2SingleReportEncodes p.header.src p.header.dst
                  { recordType := mldRecordTypeOf record_type, multicastAddress := group.bv } p.body := by
                rw [hp_src', hp_dst', hp_body', ← mld_all_routers_bv]
                exact henc_mld
              refine ⟨hrep, hsrc, hi1_v, by omega, hout2_len, p, ?_, hp_src', hp_dst', hp_hl', hp_nh',
                henc_body, ?_, ?_, ?_⟩
              · rw [hi1_v, hout2_take]
                exact hp_enc
              · intro hrt; subst hrt
                exact ⟨hrep, by rwa [hp_src'], hp_dst', hp_hl', hp_nh', henc_body⟩
              · intro hrt; subst hrt
                exact ⟨hrep, by rwa [hp_src'], hp_dst', hp_hl', hp_nh', henc_body⟩
              · intro hrt joined qSrc qHopLimit q hqSrc hqHl hjoined hqm
                subst hrt
                exact ⟨hqSrc, hqHl, hrep, hjoined, hqm, by rwa [hp_src'], hp_dst', hp_hl', hp_nh',
                  henc_body⟩
  obtain ⟨r, hr, hpost⟩ := ok_of_spec hspec
  refine ⟨r, hr, ?_⟩
  cases h : r.1 <;> cases record_type <;> simpa [h, mldRecordTypeOf] using hpost

#print axioms igmp_decode_rfc
#print axioms igmp_write_rfc
#print axioms mld_max_response_delay_rfc
#print axioms mld_decode_query_rfc
#print axioms mld_decode_report_single_rfc
#print axioms mld_write_report_single_rfc
#print axioms is_reportable_group4_rfc
#print axioms is_reportable_group6_rfc
#print axioms valid_mld_report_source_rfc
#print axioms has_group4_rfc
#print axioms join_group4_rfc
#print axioms leave_group4_rfc
#print axioms has_group6_rfc
#print axioms join_group6_rfc
#print axioms leave_group6_rfc
#print axioms write_igmp_report_packet_rfc
#print axioms write_igmp_leave_packet_rfc
#print axioms write_mld_report_packet_rfc

end IpLayerMulticast

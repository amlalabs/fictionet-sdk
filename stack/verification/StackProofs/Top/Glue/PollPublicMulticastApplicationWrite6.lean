import StackProofs.Top.Glue.PollPublicMulticastApplicationWrite4

/-! The MLDv2 writer leaves exactly `mldPacket` at the front of its buffer. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip fictionet_proto_ip
open FictionetSpec.Ip IpLayerWire
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- `b` is one MLDv2 Report with one record of `kind` in IPv6, read by the RFC's decoders. -/
structure MldPacketRead (cfg : Ipv6Config) (kind : Mld2RecordType) (src group : U128)
    (b : List UInt8) (p : Ipv6Packet) : Prop where
  encodes : Ipv6Encodes cfg p b
  source : p.header.src = src.bv
  destination : p.header.dst = mldAllMldv2Routers
  plain : p.exts = []
  hopLimit : p.header.hopLimit.toNat = 1
  nextHeader : p.header.nextHeader.toNat = MulticastWire.nhIcmpv6
  message : Mld2SingleReportEncodes p.header.src p.header.dst
    { recordType := kind, multicastAddress := group.bv } p.body

theorem mldPacket_length (kind : Mld2RecordType) (src group : U128) :
    (mldPacket kind src group).length = 68 := by
  simp [mldPacket, withChecksum, overwrite, pseudoHeader6]

/-- `write_mld_report_packet` into a buffer with room. -/
theorem mld_report_written (cfg : Ipv6Config) (src group : U128) (kind : mld.RecordType)
    (out : Slice U8) (reportable : mldReportableGroup group.bv)
    (valid : mldValidReportSource src.bv) (room : 68 ≤ out.length) :
    ∃ n out', multicast.write_mld_report_packet src group kind out = ok (some n, out') ∧
      n.val = 68 ∧
      PacketWritten (mldPacket (IpLayerMulticast.mldRecordTypeOf kind) src group) out out' ∧
      ∃ p, MldPacketRead cfg (IpLayerMulticast.mldRecordTypeOf kind) src group
        (mldPacket (IpLayerMulticast.mldRecordTypeOf kind) src group) p := by
  have spec : multicast.write_mld_report_packet src group kind out ⦃ r =>
      ∃ n, r.1 = some n ∧ n.val = 68 ∧
      PacketWritten (mldPacket (IpLayerMulticast.mldRecordTypeOf kind) src group) out r.2 ∧
      ∃ p, MldPacketRead cfg (IpLayerMulticast.mldRecordTypeOf kind) src group
        (mldPacket (IpLayerMulticast.mldRecordTypeOf kind) src group) p ⦄ := by
    have hav : out.val.length = out.length := rfl
    have h40 : ipv6.HEADER.val = 40 := by rw [IpLayerMulticast.k_ipv6_hdr]; rfl
    obtain ⟨b, hb, iff⟩ := IpLayerMulticast.is_reportable_group6_rfc group
    obtain rfl := iff.mpr reportable
    obtain ⟨b, hb', iff'⟩ := IpLayerMulticast.valid_mld_report_source_rfc src
    obtain rfl := iff'.mpr valid
    have long : ¬ Slice.len out < 68#usize := by scalar_tac
    unfold multicast.write_mld_report_packet
    rw [hb, bind_ok]
    simp only [↓reduceIte, hb', bind_ok, IpLayerMulticast.k_mld_pkt_len, long]
    step as ⟨s, back, hs, hsl, hback⟩
    have hs28 : s.length = 28 := by scalar_tac
    step with IpLayerMulticast.mld_write_report_single_spec src mld.ALL_MLDV2_ROUTERS
      { record_type := kind, multicast_address := group } s as ⟨b2, s1, hwr1⟩
    cases b2 with
    | false =>
      have := hwr1.2
      unfold mldSingleReportLen mldReportHeaderLen mldRecordHeaderLen at this
      omega
    | true =>
      obtain ⟨_, hs1_len, henc⟩ := hwr1
      have hs1v : s1.val.length = 28 := by show s1.length = 28; omega
      rw [List.take_of_length_le (by rw [hs1v]; exact Nat.le_refl _),
        IpLayerMulticast.mld_all_routers_bv] at henc
      simp only [↓reduceIte]
      have hout1 : (back s1).val = Ipv4Write.wr out.val 40 s1.val := by
        rw [hback, Slice.setSlice!_val, h40, Ipv4Write.setSlice_wr _ _ _ (by rw [hav, hs1v]; omega)]
      have hout1_len : (back s1).val.length = out.length := by
        rw [hout1, Ipv4Write.wr_length _ _ _ (by rw [hav, hs1v]; omega)]
      have head40 : (out.val.take 40).length = 40 := by rw [List.length_take, hav]; omega
      have hout1_split : (back s1).val = out.val.take 40 ++ s1.val ++ out.val.drop 68 := by
        rw [hout1]; unfold Ipv4Write.wr; rw [hs1v]
      step as ⟨s2, back1, hs2, hs2l, hback1⟩
      have hs2_val : s2.val = out.val.take 40 ++ s1.val := by
        have : s2.val = (back s1).val.take 68 := by simpa [List.slice] using hs2
        rw [this, hout1_split, List.take_left' (by rw [List.length_append, head40, hs1v])]
      have hs2_len : s2.length = 68 := by
        show s2.val.length = 68; rw [hs2_val, List.length_append, head40, hs1v]
      have hs2_drop : s2.val.drop 40 = s1.val := by rw [hs2_val, List.drop_left' head40]
      step with Ipv6Write.ipv6_header_write cfg s2
        { traffic_class := 0#u8, flow_label := 0#u32, next_header := ipv6.ICMPV6,
          hop_limit := 1#u8, source := src, destination := mld.ALL_MLDV2_ROUTERS }
        as ⟨b3, s3, hwr2⟩
      cases b3 with
      | false => exact absurd ⟨by omega, by omega, by scalar_tac⟩ hwr2.2
      | true =>
        have hw := Ipv6HeaderWritten.of (cfg := cfg) (out := s2) (out' := s3)
          (h := { traffic_class := 0#u8, flow_label := 0#u32, next_header := ipv6.ICMPV6,
                  hop_limit := 1#u8, source := src, destination := mld.ALL_MLDV2_ROUTERS }) hwr2
        have k58 : ipv6.ICMPV6 = 58#u8 := IpLayerMulticast.k_ipv6_icmpv6
        obtain ⟨p, hp⟩ := hw.encoded
          (Or.inl (by rw [k58]; rfl)) (by rw [k58]; dsimp only; decide)
          (by rw [k58]; dsimp only; decide) (by rw [k58]; dsimp only; decide)
          (by rw [k58]; dsimp only; decide) (by rw [k58]; dsimp only; decide)
          (by rw [k58]; dsimp only; decide) (by rw [k58]; dsimp only; decide)
          (by rw [k58]; dsimp only; decide)
        have hs3v : s3.val.length = 68 := by have := hw.out_length; show s3.length = 68; omega
        have routers : mld.ALL_MLDV2_ROUTERS.val = mldAllMldv2Routers.toNat := by
          rw [← IpLayerMulticast.mld_all_routers_bv]; rfl
        have pay : (s3.val.map fun x : U8 => UInt8.ofBitVec x.bv).drop 40 =
            s1.val.map fun x : U8 => UInt8.ofBitVec x.bv := by
          rw [hw.tail_eq, ← List.map_drop, hs2_drop]
        have octets : (s3.val.map fun x : U8 => UInt8.ofBitVec x.bv) =
            mldPacket (IpLayerMulticast.mldRecordTypeOf kind) src group := by
          rw [← List.take_append_drop 40 (s3.val.map fun x : U8 => UInt8.ofBitVec x.bv), pay,
            header6_octets (by rw [List.length_map, hs3v]; omega) hw.version_6 hw.traffic_class_eq
              hw.flow_label_eq (by rw [hw.payload_length_eq]; omega)
              (by rw [hw.next_header_eq, k58]; rfl) hw.hop_limit_eq hw.src_eq
              (hw.dst_eq.trans routers)]
          unfold mldPacket
          congr 1
          exact mld_octets henc
        simp only [↓reduceIte]
        have hout2 : (back1 s3).val = s3.val ++ out.val.drop 68 := by
          rw [hback1, Ipv4Write.setSlice_wr _ _ _ (by rw [hout1_len, hs3v]; omega),
            Ipv4Write.wr_zero, hs3v, hout1_split,
            List.drop_left' (by rw [List.length_append, head40, hs1v])]
        have source : p.header.src = src.bv := BitVec.eq_of_toNat_eq hp.src_eq
        have destination : p.header.dst = mldAllMldv2Routers :=
          BitVec.eq_of_toNat_eq (hp.dst_eq.trans routers)
        rw [WP.spec_ok]
        refine ⟨68#usize, rfl, rfl, ⟨?_, ?_, ?_⟩, p, ?_⟩
        · show (back1 s3).val.length = out.val.length
          rw [hout2, List.length_append, hs3v, List.length_drop, hav]; omega
        · rw [mldPacket_length, hout2, List.take_left' hs3v, octets]
        · rw [mldPacket_length, hout2, List.drop_left' hs3v]
        · exact
            { encodes := octets ▸ hp.encodes
              source := source
              destination := destination
              plain := hp.exts_eq
              hopLimit := hp.hop_limit_eq
              nextHeader := by rw [hp.next_header_eq, k58]; rfl
              message := by
                rw [source, destination, hp.body_eq, ← List.map_drop, hs2_drop]
                exact henc }
  obtain ⟨⟨o, out'⟩, run, n, rfl, nv, written, read⟩ := ok_of_spec spec
  exact ⟨n, out', run, nv, written, read⟩

end StackGlue.Poll

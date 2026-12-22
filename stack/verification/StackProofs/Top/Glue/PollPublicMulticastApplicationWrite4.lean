import StackProofs.Top.Glue.PollPublicMulticastApplicationOctets

/-! The two IGMPv2 writers leave exactly `igmpPacket` at the front of their buffer. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip fictionet_proto_ip
open FictionetSpec.Ip IpLayerWire
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- `b` is one IGMPv2 message of `kind` in IPv4, read by the RFC's decoders. -/
structure IgmpPacketRead (kind : Igmp2Kind) (src dst group : U32) (b : List UInt8)
    (d : Ipv4Datagram) : Prop where
  encodes : Ipv4Encodes d b
  source : d.header.src = src.bv
  destination : d.header.dst = dst.bv
  plain : d.header.options = []
  ttl : d.header.ttl.toNat = 1
  protocol : d.header.protocol.toNat = igmpProtocol
  message : Igmp2Encodes { kind := kind, maxRespTime := 0#8, group := group.bv } d.payload

/-- The writer put `octets` at the front of `out` and kept the rest. -/
structure PacketWritten (octets : List UInt8) (out out' : Slice U8) : Prop where
  length_eq : out'.length = out.length
  front : (out'.val.take octets.length).map (fun x : U8 => UInt8.ofBitVec x.bv) = octets
  rest : out'.val.drop octets.length = out.val.drop octets.length

/-- The first 20 octets `ipv4.write` leaves for an IGMP message. -/
private theorem igmpHeader_octets {src dst : U32} {s2 s3 : Slice U8} {d : Ipv4Datagram}
    (len : s2.length = 28)
    (run : ipv4.write s2 { tos := 0#u8, identification := 0#u16, dont_fragment := true, ttl := 1#u8
                           protocol := igmp.PROTOCOL, source := src, destination := dst } =
      ok (true, s3))
    (encodes : Ipv4Encodes d (s3.val.map fun x : U8 => UInt8.ofBitVec x.bv)) :
    (s3.val.map fun x : U8 => UInt8.ofBitVec x.bv).take 20 =
      withChecksum ([0x45, 0, 0, 28, 0, 0, 0x40, 0, 1, 2, 0, 0] ++ natBytes 4 src.val ++
        natBytes 4 dst.val) 10 := by
  obtain ⟨r, run', -, -, t1, t0, i1, i0, f1, f0, c0, c1, S, D, val, ht, hi, hf, lenS, lenD, hS, hD, -⟩ :=
    ok_of_spec (Ipv4Write.write_spec s2 _ (by omega) (by omega))
  obtain rfl : (true, s3) = r := Result.ok_injective (run.symm.trans run')
  dsimp only at val ht hi hf hS hD
  simp only [↓reduceIte] at hf
  have k2 : igmp.PROTOCOL = 2#u8 := IpLayerMulticast.k_igmp_proto
  have et1 : t1 = 0#u8 := UScalar.eq_of_val_eq (by scalar_tac)
  have et0 : t0 = 28#u8 := UScalar.eq_of_val_eq (by scalar_tac)
  have ei1 : i1 = 0#u8 := UScalar.eq_of_val_eq (by scalar_tac)
  have ei0 : i0 = 0#u8 := UScalar.eq_of_val_eq (by scalar_tac)
  have ef1 : f1 = 64#u8 := UScalar.eq_of_val_eq (by scalar_tac)
  have ef0 : f0 = 0#u8 := UScalar.eq_of_val_eq (by scalar_tac)
  have wS : (S.map fun x : U8 => UInt8.ofBitVec x.bv) = natBytes 4 src.val := by
    rw [← hS]; exact (beNat_of_wire_length _ 4 (by simpa using lenS)).symm
  have wD : (D.map fun x : U8 => UInt8.ofBitVec x.bv) = natBytes 4 dst.val := by
    rw [← hD]; exact (beNat_of_wire_length _ 4 (by simpa using lenD)).symm
  have split : (s3.val.map fun x : U8 => UInt8.ofBitVec x.bv) =
      ([0x45, 0, 0, 28, 0, 0, 0x40, 0, 1, 2, UInt8.ofBitVec c0.bv, UInt8.ofBitVec c1.bv] ++
        natBytes 4 src.val ++ natBytes 4 dst.val) ++
        (s2.val.drop 20).map fun x : U8 => UInt8.ofBitVec x.bv := by
    rw [val, List.map_append, Ipv4Encode.hdrList, k2, et1, et0, ei1, ei0, ef1, ef0]
    simp only [List.map_append, wS, wD, List.append_nil]
    rfl
  have summed := encodes.fields.checksummed
  have ihl : v4HeaderLen (s3.val.map fun x : U8 => UInt8.ofBitVec x.bv) = 20 := by
    unfold v4HeaderLen v4Ihl
    rw [split]
    have first : byteAt (([0x45, 0, 0, 28, 0, 0, 0x40, 0, 1, 2, UInt8.ofBitVec c0.bv,
        UInt8.ofBitVec c1.bv] ++ natBytes 4 src.val ++ natBytes 4 dst.val) ++
        (s2.val.drop 20).map fun x : U8 => UInt8.ofBitVec x.bv) 0 = 69 := rfl
    rw [first]
  rw [ihl] at summed
  have front : (s3.val.map fun x : U8 => UInt8.ofBitVec x.bv).take 20 =
      [0x45, 0, 0, 28, 0, 0, 0x40, 0, 1, 2, UInt8.ofBitVec c0.bv, UInt8.ofBitVec c1.bv] ++
        natBytes 4 src.val ++ natBytes 4 dst.val := by
    rw [split, List.take_left' (by simp)]
  exact eq_withChecksum summed (by rw [front]; rfl)

/-- The part the two IGMP writers share. -/
private def igmpBody (kind : igmp.Kind) (src dst group : U32) (out : Slice U8) (i1 : Usize) :
    Result (Option Usize × Slice U8) := do
  let (s, index_mut_back) ←
    core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) out
      { start := ipv4.HEADER_MIN, «end» := i1 }
  let (b1, s1) ← igmp.write s { kind := kind, max_resp_time := 0#u8, group }
  if b1 then
    let out1 := index_mut_back s1
    let (s2, index_mut_back1) ←
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) out1
        { «end» := i1 }
    let (b2, s3) ← ipv4.write s2
      { tos := 0#u8, identification := 0#u16, dont_fragment := true, ttl := 1#u8
        protocol := igmp.PROTOCOL, source := src, destination := dst }
    if b2 then
      let out2 := index_mut_back1 s3
      ok (some i1, out2)
    else
      let out2 := index_mut_back1 s3
      ok (none, out2)
  else
    let out1 := index_mut_back s1
    ok (none, out1)

theorem igmpPacket_length (kind : Igmp2Kind) (src dst group : U32) :
    (igmpPacket kind src dst group).length = 28 := by
  simp [igmpPacket, withChecksum, overwrite]

private theorem igmpBody_spec (kind : igmp.Kind) (notQuery : kind ≠ .Query)
    (src dst group : U32) (out : Slice U8) (i1 : Usize) (hi1 : i1.val = 28)
    (room : 28 ≤ out.length) :
    igmpBody kind src dst group out i1 ⦃ r => r.1 = some i1 ∧
      PacketWritten (igmpPacket (IpLayerMulticast.igmpKindOf kind) src dst group) out r.2 ∧
      ∃ d, IgmpPacketRead (IpLayerMulticast.igmpKindOf kind) src dst group
        (igmpPacket (IpLayerMulticast.igmpKindOf kind) src dst group) d ⦄ := by
  have hav : out.val.length = out.length := rfl
  have h20 : ipv4.HEADER_MIN.val = 20 := by rw [IpLayerMulticast.k_ipv4_hdr_min]; rfl
  unfold igmpBody
  step as ⟨s, back, hs, hsl, hback⟩
  have hs8 : s.length = 8 := by scalar_tac
  step with IpLayerMulticast.igmp_write_spec s { kind := kind, max_resp_time := 0#u8, group := group }
    as ⟨b1, s1, hwr1⟩
  cases b1 with
  | false =>
    have := hwr1.2
    unfold igmpHeaderLen at this
    omega
  | true =>
    obtain ⟨_, hs1_len, henc⟩ := hwr1
    have hs1v : s1.val.length = 8 := by show s1.length = 8; omega
    rw [List.take_of_length_le (by rw [hs1v]; exact Nat.le_refl _)] at henc
    simp only [↓reduceIte]
    have hout1 : (back s1).val = Ipv4Write.wr out.val 20 s1.val := by
      rw [hback, Slice.setSlice!_val, h20, Ipv4Write.setSlice_wr _ _ _ (by rw [hav, hs1v]; omega)]
    have hout1_len : (back s1).val.length = out.length := by
      rw [hout1, Ipv4Write.wr_length _ _ _ (by rw [hav, hs1v]; omega)]
    have head20 : (out.val.take 20).length = 20 := by rw [List.length_take, hav]; omega
    have hout1_split : (back s1).val = out.val.take 20 ++ s1.val ++ out.val.drop 28 := by
      rw [hout1]; unfold Ipv4Write.wr; rw [hs1v]
    step as ⟨s2, back1, hs2, hs2l, hback1⟩
    have hs2_val : s2.val = out.val.take 20 ++ s1.val := by
      have : s2.val = (back s1).val.take 28 := by rw [hi1] at hs2; simpa [List.slice] using hs2
      rw [this, hout1_split, List.take_left' (by rw [List.length_append, head20, hs1v])]
    have hs2_len : s2.length = 28 := by
      show s2.val.length = 28; rw [hs2_val, List.length_append, head20, hs1v]
    have hs2_drop : s2.val.drop 20 = s1.val := by rw [hs2_val, List.drop_left' head20]
    obtain ⟨s3, d, hrun, hd⟩ := Ipv4Write.header_written s2
      { tos := 0#u8, identification := 0#u16, dont_fragment := true, ttl := 1#u8
        protocol := igmp.PROTOCOL, source := src, destination := dst } (by omega) (by omega)
    rw [hrun, bind_ok]
    show (ok (some i1, back1 s3) : Result (Option Usize × Slice U8)) ⦃ _ ⦄
    rw [WP.spec_ok]
    have hs3v : s3.val.length = 28 := by have := hd.length_eq; show s3.length = 28; omega
    have pay : (s3.val.map fun x : U8 => UInt8.ofBitVec x.bv).drop 20 =
        s1.val.map fun x : U8 => UInt8.ofBitVec x.bv := by
      rw [hd.drop_eq, ← List.map_drop, hs2_drop]
    have octets : (s3.val.map fun x : U8 => UInt8.ofBitVec x.bv) =
        igmpPacket (IpLayerMulticast.igmpKindOf kind) src dst group := by
      rw [← List.take_append_drop 20 (s3.val.map fun x : U8 => UInt8.ofBitVec x.bv),
        igmpHeader_octets hs2_len hrun hd.encodes, pay]
      unfold igmpPacket
      congr 1
      refine igmp_octets (by cases kind <;> first | exact absurd rfl notQuery | (intro h; cases h)) ?_
      cases kind <;> first | exact absurd rfl notQuery | exact henc
    have hout2 : (back1 s3).val = s3.val ++ out.val.drop 28 := by
      rw [hback1, Ipv4Write.setSlice_wr _ _ _ (by rw [hout1_len, hs3v]; omega), Ipv4Write.wr_zero,
        hs3v, hout1_split, List.drop_left' (by rw [List.length_append, head20, hs1v])]
    refine ⟨rfl, ⟨?_, ?_, ?_⟩, d, ?_⟩
    · show (back1 s3).val.length = out.val.length
      rw [hout2, List.length_append, hs3v, List.length_drop, hav]; omega
    · rw [igmpPacket_length, hout2, List.take_left' hs3v, octets]
    · rw [igmpPacket_length, hout2, List.drop_left' hs3v]
    · exact
        { encodes := octets ▸ hd.encodes
          source := BitVec.eq_of_toNat_eq hd.src_eq
          destination := BitVec.eq_of_toNat_eq hd.dst_eq
          plain := hd.options_nil
          ttl := hd.ttl_eq
          protocol := by rw [hd.protocol_eq, IpLayerMulticast.k_igmp_proto]; rfl
          message := by
            rw [hd.payload_eq, ← List.map_drop, hs2_drop]
            cases kind <;> first | exact absurd rfl notQuery | exact henc }

/-- `write_igmp_report_packet` into a buffer with room. -/
theorem igmp_report_written (src group : U32) (out : Slice U8)
    (reportable : igmpReportableGroup group.bv) (room : 28 ≤ out.length) :
    ∃ n out', multicast.write_igmp_report_packet src group out = ok (some n, out') ∧ n.val = 28 ∧
      PacketWritten (igmpPacket .v2Report src group group) out out' ∧
      ∃ d, IgmpPacketRead .v2Report src group group (igmpPacket .v2Report src group group) d := by
  obtain ⟨b, hb, iff⟩ := IpLayerMulticast.is_reportable_group4_rfc group
  obtain rfl := iff.mpr reportable
  obtain ⟨⟨o, out'⟩, run, rfl, written, read⟩ :=
    ok_of_spec (igmpBody_spec .V2Report (by simp) src group group out 28#usize rfl room)
  refine ⟨28#usize, out', ?_, rfl, written, read⟩
  have long : ¬ Slice.len out < 28#usize := by scalar_tac
  unfold multicast.write_igmp_report_packet
  rw [hb]
  simp only [bind_ok, ↓reduceIte, IpLayerMulticast.k_igmp_pkt_len, long]
  exact run

/-- `write_igmp_leave_packet` into a buffer with room. -/
theorem igmp_leave_written (src group : U32) (out : Slice U8)
    (reportable : igmpReportableGroup group.bv) (room : 28 ≤ out.length) :
    ∃ n out', multicast.write_igmp_leave_packet src group out = ok (some n, out') ∧ n.val = 28 ∧
      PacketWritten (igmpPacket .leave src igmp.ALL_ROUTERS group) out out' ∧
      ∃ d, IgmpPacketRead .leave src igmp.ALL_ROUTERS group
        (igmpPacket .leave src igmp.ALL_ROUTERS group) d := by
  obtain ⟨b, hb, iff⟩ := IpLayerMulticast.is_reportable_group4_rfc group
  obtain rfl := iff.mpr reportable
  obtain ⟨⟨o, out'⟩, run, rfl, written, read⟩ :=
    ok_of_spec (igmpBody_spec .Leave (by simp) src igmp.ALL_ROUTERS group out 28#usize rfl room)
  refine ⟨28#usize, out', ?_, rfl, written, read⟩
  have long : ¬ Slice.len out < 28#usize := by scalar_tac
  unfold multicast.write_igmp_leave_packet
  rw [hb]
  simp only [bind_ok, ↓reduceIte, IpLayerMulticast.k_igmp_pkt_len, long]
  exact run

end StackGlue.Poll

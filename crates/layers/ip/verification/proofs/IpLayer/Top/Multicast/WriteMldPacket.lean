import IpLayer.Lemmas.SpecFields.Ipv6Codec
import IpLayer.Top.Multicast.WriteIgmpPacket

/-! # What `write_mld_report_packet` writes

The IPv6 header, the Hop-by-Hop Options header with the Router Alert and the MLDv2 Report of one
record: `mldPacket`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip fictionet_proto_ip IpLayerWire FictionetSpec.Ip IpLayerTop
open Ipv4Write (wr wr_length setSlice_wr)
set_option autoImplicit false

namespace IpLayerMulticast

theorem mldPacket_length (kind : Mld2RecordType) (src group : U128) :
    (mldPacket kind src group).length = 76 := by
  simp [mldPacket, withChecksum, overwrite, pseudoHeader6]

/-- What `mld::write_v2_report_single` writes over 28 octets. -/
theorem mld_message_written (src group : U128) (kind : mld.RecordType) (out : Slice U8)
    (long : out.length = 28) :
    ∃ r, mld.write_v2_report_single src mld.ALL_MLDV2_ROUTERS
        { record_type := kind, multicast_address := group } out = ok (true, r) ∧
      r.val.length = 28 ∧
      Mld2SingleReportEncodes src.bv mldAllMldv2Routers
        { recordType := mldRecordTypeOf kind, multicastAddress := group.bv } (wire r.val) ∧
      wire r.val = (withChecksum (pseudoHeader6 src.bv mldAllMldv2Routers 28 58 ++
        [143, 0, 0, 0, 0, 0, 0, 1, UInt8.ofNat (mldRecordTypeOf kind).wireType, 0, 0, 0] ++
        natBytes 16 group.val) 42).drop 40 := by
  obtain ⟨⟨b, r⟩, run, post⟩ := ok_of_spec (mld_write_report_single_spec src mld.ALL_MLDV2_ROUTERS
    { record_type := kind, multicast_address := group } out)
  cases b with
  | false =>
    have := post.2
    unfold mldSingleReportLen mldReportHeaderLen mldRecordHeaderLen at this
    omega
  | true =>
    obtain ⟨-, len, encodes⟩ := post
    have len' : r.val.length = 28 := by show r.length = 28; rw [len, long]
    rw [List.take_of_length_le (by rw [len']; exact Nat.le_refl _), mld_all_routers_bv] at encodes
    exact ⟨r, run, len', encodes, mld_octets encodes⟩

/-- The 40 octets `ipv6::write` puts before 36 of payload. -/
private theorem ipv6_header_written (src : U128) (out : Slice U8) (long : out.length = 76) :
    ∃ r, ipv6.write out { traffic_class := 0#u8, flow_label := 0#u32, next_header := ipv6.HOP_BY_HOP
                          hop_limit := 1#u8, source := src, destination := mld.ALL_MLDV2_ROUTERS } =
        ok (true, r) ∧ r.val.length = 76 ∧ (wire r.val).drop 40 = (wire out.val).drop 40 ∧
      (wire r.val).take 40 = [0x60, 0, 0, 0, 0, 36, 0, 1] ++ natBytes 16 src.val ++
        natBytes 16 mldAllMldv2Routers.toNat := by
  obtain ⟨⟨b, r⟩, run, post⟩ := ok_of_spec (Ipv6Write.ipv6_header_write
    ⟨fun _ => true, fun _ => true, fun _ => 0⟩ out
    { traffic_class := 0#u8, flow_label := 0#u32, next_header := ipv6.HOP_BY_HOP
      hop_limit := 1#u8, source := src, destination := mld.ALL_MLDV2_ROUTERS })
  cases b with
  | false => exact absurd ⟨by omega, by omega, by scalar_tac⟩ post.2
  | true =>
    have w := Ipv6HeaderWritten.of (cfg := ⟨fun _ => true, fun _ => true, fun _ => 0⟩) (out := out)
      (out' := r) (h := { traffic_class := 0#u8, flow_label := 0#u32, next_header := ipv6.HOP_BY_HOP
                          hop_limit := 1#u8, source := src, destination := mld.ALL_MLDV2_ROUTERS }) post
    have len : r.val.length = 76 := by have := w.out_length; show r.length = 76; omega
    have hop : ipv6.HOP_BY_HOP = 0#u8 := ProtoIp.ipv6_HOP_BY_HOP_eq
    refine ⟨r, run, len, w.tail_eq, header6_octets (by simp [wire, len]) w.version_6
      w.traffic_class_eq w.flow_label_eq (by erw [w.payload_length_eq]; omega)
      (by erw [w.next_header_eq, hop]; rfl) w.hop_limit_eq w.src_eq ?_⟩
    rw [← mld_all_routers_bv]; exact w.dst_eq

private theorem hop_by_hop_octets : (Array.to_slice multicast.MLD_HOP_BY_HOP).val =
    [58#u8, 0#u8, 5#u8, 2#u8, 0#u8, 0#u8, 1#u8, 0#u8] := by
  rw [to_slice_val]
  unfold multicast.MLD_HOP_BY_HOP
  rw [ProtoIp.ipv6_ICMPV6_eq]
  rfl

/-- RFC 3810 5, 5.2.13, 5.2.14, 6.1: `write_mld_report_packet` writes the packet of the Report for a
group a host reports, from a source a Report may have, when `out` holds it, and otherwise
nothing. -/
theorem write_mld_report_packet_spec (src group : U128) (kind : mld.RecordType) (out : Slice U8) :
    ∃ r, multicast.write_mld_report_packet src group kind out = ok r ∧
      match r.1 with
      | some n => mldReportableGroup group.bv ∧ mldValidReportSource src.bv ∧ 76 ≤ out.length ∧
          n.val = 76 ∧ PacketWritten (mldPacket (mldRecordTypeOf kind) src group) out r.2
      | none => r.2 = out ∧
          (¬ mldReportableGroup group.bv ∨ ¬ mldValidReportSource src.bv ∨ out.length < 76) := by
  have hlen : out.val.length = out.length := rfl
  obtain ⟨b, hb, iff⟩ := is_reportable_group6_rfc group
  cases b with
  | false =>
    refine ⟨(none, out), ?_, rfl, .inl fun yes => by cases iff.mpr yes⟩
    unfold multicast.write_mld_report_packet
    simp only [hb, bind_ok, Bool.false_eq_true, ↓reduceIte]
  | true =>
  obtain ⟨b, hv, valid⟩ := valid_mld_report_source_rfc src
  cases b with
  | false =>
    refine ⟨(none, out), ?_, rfl, .inr (.inl fun yes => by cases valid.mpr yes)⟩
    unfold multicast.write_mld_report_packet
    simp only [hb, hv, bind_ok, Bool.false_eq_true, ↓reduceIte]
  | true =>
  by_cases short : Slice.len out < 76#usize
  · refine ⟨(none, out), ?_, rfl, .inr (.inr (by scalar_tac))⟩
    unfold multicast.write_mld_report_packet
    simp only [hb, hv, bind_ok, ↓reduceIte, IpEffect.multicast_MLD_REPORT_PACKET_LEN_eq, short]
  have room : 76 ≤ out.length := by scalar_tac
  obtain ⟨p1, b1, r1, q1⟩ := slice_range_mut_ok out { start := 48#usize, «end» := 76#usize }
    (by simp) (by simpa using room)
  obtain ⟨m, r2, lm, -, octets⟩ := mld_message_written src group kind p1
    (by rw [q1.length_eq]; rfl)
  have v3 : (b1 m).val = out.val.take 48 ++ m.val ++ out.val.drop 76 := by
    rw [q1.back_eq, setSlice_wr _ _ _ (by simp only []; simp; omega)]
    unfold wr; rw [lm]; rfl
  have front : (out.val.take 48).length = 48 := by simp; omega
  have l3 : (b1 m).val.length = out.length := by
    rw [v3, List.length_append, List.length_append, front, lm, List.length_drop]; omega
  obtain ⟨p4, b4, r4, q4⟩ := slice_to_mut_ok (b1 m) { «end» := 76#usize }
    (by show 76 ≤ (b1 m).val.length; omega)
  have v4 : p4.val = out.val.take 48 ++ m.val := by
    rw [q4.val_eq, v3]
    simp only [List.slice, List.drop_zero]
    exact List.take_left' (by rw [List.length_append, front, lm]; rfl)
  obtain ⟨h, r5, l5, tail, head⟩ := ipv6_header_written src p4 (by rw [q4.length_eq]; rfl)
  have v6 : (b4 h).val = h.val ++ out.val.drop 76 := by
    rw [q4.back_eq, setSlice_wr _ _ _ (by omega), Ipv4Write.wr_zero, l5, v3,
      List.drop_left' (by rw [List.length_append, front, lm])]
  have l6 : (b4 h).val.length = out.length := by
    rw [v6, List.length_append, l5, List.length_drop]; omega
  obtain ⟨p7, b7, r7, c7, v7⟩ := copy_range_ok (b4 h) (Array.to_slice multicast.MLD_HOP_BY_HOP)
    40#usize 48#usize (by rw [to_slice_len]; rfl) (by show 48 ≤ (b4 h).val.length; omega)
  have rest : wire (h.val.drop 48) = wire m.val := by
    have after : (wire h.val).drop 48 = (wire p4.val).drop 48 := by
      rw [show 48 = 40 + 8 from rfl, ← List.drop_drop, tail, List.drop_drop]
    rw [v4, wire_append, List.drop_left' (by simp [wire]; omega)] at after
    rw [← after]; exact List.map_drop
  have v8 : (b7 (Array.to_slice multicast.MLD_HOP_BY_HOP)).val =
      (h.val.take 40 ++ [58#u8, 0#u8, 5#u8, 2#u8, 0#u8, 0#u8, 1#u8, 0#u8] ++ h.val.drop 48) ++
        out.val.drop 76 := by
    rw [v7, hop_by_hop_octets, v6]
    unfold wr
    rw [List.take_append_of_le_length (by rw [l5]; decide),
      List.drop_append_of_le_length (by rw [l5]; decide)]
    simp only [List.append_assoc]
    rfl
  have whole : (h.val.take 40 ++ [58#u8, 0#u8, 5#u8, 2#u8, 0#u8, 0#u8, 1#u8, 0#u8] ++
      h.val.drop 48).length = 76 := by simp [l5]
  refine ⟨(some 76#usize, b7 (Array.to_slice multicast.MLD_HOP_BY_HOP)), ?_, iff.mp rfl,
    valid.mp rfl, room, rfl, ?_, ?_, ?_⟩
  · unfold multicast.write_mld_report_packet
    simp only [hb, hv, bind_ok, ↓reduceIte, IpEffect.multicast_MLD_REPORT_PACKET_LEN_eq, IpEffect.multicast_MLD_REPORT_AT_eq, short, r1, r2, r4, r5,
      ProtoIp.ipv6_HEADER_eq, r7, c7, lift, Std.uncurry_apply_pair]
  · show (b7 _).val.length = _
    rw [v8, List.length_append, whole, List.length_drop]; omega
  · have hop : wire [58#u8, 0#u8, 5#u8, 2#u8, 0#u8, 0#u8, 1#u8, 0#u8] =
        [58, 0, 5, 2, 0, 0, 1, 0] := rfl
    have start : wire (h.val.take 40) = (wire h.val).take 40 := List.map_take
    rw [mldPacket_length, v8, List.take_left' whole, wire_append, wire_append, start, head, rest,
      octets, hop]
    unfold mldPacket
    simp only [List.append_assoc]
  · rw [mldPacket_length, v8, List.drop_left' whole]

end IpLayerMulticast

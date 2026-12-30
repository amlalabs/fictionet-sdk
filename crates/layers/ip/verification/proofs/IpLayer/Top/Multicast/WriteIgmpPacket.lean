import IpLayer.Top.Form.Groups
import IpLayer.Top.Multicast.CopyOctets
import IpLayer.Top.Multicast.GroupTables
import IpLayer.Top.Multicast.MessageOctets

/-! # What `write_igmp_packet` writes

`write_igmp_header` writes the 24 octets of the IPv4 header with the Router Alert option,
`igmp::write` the 8 octets of the message, and `write_igmp_packet` both: `igmpPacket`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire FictionetSpec.Ip IpLayerTop
open Ipv4Write (wr wr_length setSlice_wr)
set_option autoImplicit false

namespace IpLayerMulticast

/-- The writer put `octets` at the front of `out` and kept the rest. -/
structure PacketWritten (octets : List UInt8) (out out' : Slice U8) : Prop where
  length_eq : out'.length = out.length
  front : wire (out'.val.take octets.length) = octets
  rest : out'.val.drop octets.length = out.val.drop octets.length

/-- The 24 octets of an IGMP packet's IPv4 header with the checksum field `c`. -/
def igmpHdr (c : List U8) (src dst : U32) : List U8 :=
  [0x46#u8, 0#u8] ++ Wire.beBytes 2 32 ++ [0#u8, 0#u8, 0x40#u8, 0#u8, 1#u8, 2#u8] ++ c ++
    (Wire.beBytes 4 src.val ++ Wire.beBytes 4 dst.val ++ [0x94#u8, 4#u8, 0#u8, 0#u8])

/-- The header with its checksum. -/
def igmpHeader (src dst : U32) : List U8 :=
  igmpHdr (Wire.beBytes 2 (Wire.internetChecksum (igmpHdr [0#u8, 0#u8] src dst))) src dst

theorem igmpHeader_length (src dst : U32) : (igmpHeader src dst).length = 24 := rfl

/-- The header is the front of `igmpPacket`. -/
theorem igmpPacket_eq (kind : Igmp2Kind) (src dst group : U32) :
    igmpPacket kind src dst group = wire (igmpHeader src dst) ++
      withChecksum ([UInt8.ofNat kind.wireType, 0, 0, 0] ++ natBytes 4 group.val) 2 := by
  have h := withChecksum_at
    ([0x46#u8, 0#u8] ++ Wire.beBytes 2 32 ++ [0#u8, 0#u8, 0x40#u8, 0#u8, 1#u8, 2#u8]) [0#u8, 0#u8]
    (Wire.beBytes 4 src.val ++ Wire.beBytes 4 dst.val ++ [0x94#u8, 4#u8, 0#u8, 0#u8]) rfl 10 rfl
  unfold igmpPacket igmpHeader igmpHdr
  rw [← h]
  congr 2
  simp only [wire_append, IcmpChecksum.natBytes_wire, List.append_assoc]
  rfl

theorem igmpPacket_length (kind : Igmp2Kind) (src dst group : U32) :
    (igmpPacket kind src dst group).length = 32 := by
  simp [igmpPacket, withChecksum, overwrite]

theorem igmpPacket_version (kind : Igmp2Kind) (src dst group : U32) :
    byteAt (igmpPacket kind src dst group) 0 / 16 = 4 := by
  rw [igmpPacket_eq, show byteAt _ 0 = 70 from rfl]

theorem igmpPacket_protocol (kind : Igmp2Kind) (src dst group : U32) :
    v4Protocol (igmpPacket kind src dst group) = 2 := by
  rw [igmpPacket_eq]; rfl

/-- The header `write_igmp_header` writes over the first 24 octets of `h`. -/
theorem write_igmp_header_val (src d : U32) (h : Slice U8) (h24 : 24 ≤ h.length) :
    ∃ r, multicast.write_igmp_header src d h = ok r ∧
      r.val = igmpHeader src d ++ h.val.drop 24 := by
  have hc : (UScalar.cast .U16 32#usize : U16).val = 32 := by
    rw [UScalar.cast_val_eq]; simp
  have hlen : 24 ≤ h.val.length := h24
  have w0 := Wrote.start h
  unfold multicast.write_igmp_header
  rw [IpEffect.multicast_IGMP_IPV4_HEADER_eq, IpEffect.igmp_PROTOCOL_eq, IpEffect.multicast_IGMP_PACKET_LEN_eq]
  simp only [lift, bind_ok]
  obtain ⟨h1, r1, w1⟩ := w0.update 0#usize 70#u8 (by simp) (by simp; omega)
  obtain ⟨h2, r2, w2⟩ := w1.update 1#usize 0#u8 (by simp) (by simp; omega)
  obtain ⟨p3, b3, r3, c3, w3⟩ := w2.copy 2#usize 4#usize
    (Array.to_slice (core.num.U16.to_be_bytes (UScalar.cast .U16 32#usize))) (by simp)
    (by simp) (by simp; omega)
  obtain ⟨p4, b4, r4, c4, w4⟩ := w3.copy 4#usize 6#usize
    (Array.to_slice (Array.repeat 2#usize 0#u8)) (by simp)
    (by simp) (by simp; omega)
  obtain ⟨p5, b5, r5, c5, w5⟩ := w4.copy 6#usize 8#usize
    (Array.to_slice (Array.make 2#usize [64#u8, 0#u8])) (by simp)
    (by simp) (by simp; omega)
  obtain ⟨h6, r6, w6⟩ := w5.update 8#usize 1#u8 (by simp)
    (by simp; omega)
  obtain ⟨h7, r7, w7⟩ := w6.update 9#usize 2#u8 (by simp)
    (by simp; omega)
  obtain ⟨p8, b8, r8, c8, w8⟩ := w7.copy 10#usize 12#usize
    (Array.to_slice (Array.repeat 2#usize 0#u8)) (by simp)
    (by simp) (by simp; omega)
  obtain ⟨p9, b9, r9, c9, w9⟩ := w8.copy 12#usize 16#usize
    (Array.to_slice (core.num.U32.to_be_bytes src)) (by simp)
    (by simp) (by simp; omega)
  obtain ⟨p10, b10, r10, c10, w10⟩ := w9.copy 16#usize 20#usize
    (Array.to_slice (core.num.U32.to_be_bytes d)) (by simp)
    (by simp) (by simp; omega)
  obtain ⟨p11, b11, r11, c11, w11⟩ := w10.copy 20#usize 24#usize
    (Array.to_slice (Array.make 4#usize [148#u8, 4#u8, 0#u8, 0#u8])) (by simp)
    (by simp) (by simp; omega)
  have v11 := w11.val_eq
  have e11 : ([] ++ [70#u8] ++ [0#u8] ++
      (Array.to_slice (core.num.U16.to_be_bytes (UScalar.cast .U16 32#usize))).val ++
      (Array.to_slice (Array.repeat 2#usize 0#u8)).val ++
      (Array.to_slice (Array.make 2#usize [64#u8, 0#u8])).val ++ [1#u8] ++ [2#u8] ++
      (Array.to_slice (Array.repeat 2#usize 0#u8)).val ++
      (Array.to_slice (core.num.U32.to_be_bytes src)).val ++
      (Array.to_slice (core.num.U32.to_be_bytes d)).val ++
      (Array.to_slice (Array.make 4#usize [148#u8, 4#u8, 0#u8, 0#u8])).val) =
      igmpHdr [0#u8, 0#u8] src d := by
    simp only [to_slice_val, Ipv4Write.u16_to_be_bytes, CodecMeaning.u32_to_be_bytes, hc]
    rfl
  have l24 : (igmpHdr [0#u8, 0#u8] src d).length = 24 := rfl
  rw [e11, l24] at v11
  obtain ⟨s, r12, v12⟩ := index_to_ok (b11 _) 24#usize (by rw [w11.length]; exact hlen)
  rw [v11, show (24#usize : Usize).val = 24 from rfl, List.take_left' l24] at v12
  obtain ⟨sum, r13, v13⟩ := internet_val s
  rw [v12] at v13
  obtain ⟨p14, b14, r14, c14, v14⟩ := copy_over_ok (b11 _) (Array.to_slice
    (core.num.U16.to_be_bytes sum))
    ([0x46#u8, 0#u8] ++ Wire.beBytes 2 32 ++ [0#u8, 0#u8, 0x40#u8, 0#u8, 1#u8, 2#u8])
    [0#u8, 0#u8]
    ((Wire.beBytes 4 src.val ++ Wire.beBytes 4 d.val ++ [0x94#u8, 4#u8, 0#u8, 0#u8]) ++
      h.val.drop 24)
    (by rw [v11]; unfold igmpHdr; simp only [List.append_assoc]) 10#usize 12#usize rfl rfl
    (by simp)
  refine ⟨b14 (Array.to_slice (core.num.U16.to_be_bytes sum)), ?_, ?_⟩
  · simp only [r1, r2, r3, c3, r4, c4, r5, c5, r6, r7, r8, c8, r9, c9, r10, c10, r11, c11, r12,
      r13, r14, c14, bind_ok, Std.uncurry_apply_pair]
  · rw [v14, to_slice_val, Ipv4Write.u16_to_be_bytes, v13]
    unfold igmpHeader
    generalize Wire.beBytes 2 (Wire.internetChecksum _) = c
    unfold igmpHdr
    simp only [List.append_assoc]

/-- The address a message of `kind` about `group` goes to: a Leave to all routers. -/
def igmpTo (kind : igmp.Kind) (group : U32) : U32 :=
  match kind with
  | .Leave => igmp.ALL_ROUTERS
  | _ => group

/-- What `igmp::write` writes over 8 octets. -/
theorem igmp_message_written (kind : igmp.Kind) (notQuery : kind ≠ .Query) (group : U32)
    (out : Slice U8) (eight : out.length = 8) :
    ∃ r, igmp.write out { kind := kind, max_resp_time := 0#u8, group := group } = ok (true, r) ∧
      r.val.length = 8 ∧
      Igmp2Encodes { kind := igmpKindOf kind, maxRespTime := 0#8, group := group.bv } (wire r.val) ∧
      wire r.val = withChecksum ([UInt8.ofNat (igmpKindOf kind).wireType, 0, 0, 0] ++
        natBytes 4 group.val) 2 := by
  obtain ⟨⟨b, r⟩, run, post⟩ := ok_of_spec
    (igmp_write_spec out { kind := kind, max_resp_time := 0#u8, group := group })
  cases b with
  | false => have := post.2; unfold igmpHeaderLen at this; omega
  | true =>
    obtain ⟨-, len, encodes⟩ := post
    have len' : r.val.length = 8 := by show r.length = 8; rw [len, eight]
    rw [List.take_of_length_le (by rw [len']; exact Nat.le_refl _)] at encodes
    have encodes' : Igmp2Encodes { kind := igmpKindOf kind, maxRespTime := 0#8, group := group.bv }
        (wire r.val) := by
      cases kind <;> first | exact absurd rfl notQuery | exact encodes
    exact ⟨r, run, len', encodes', igmp_octets
      (by cases kind <;> first | exact absurd rfl notQuery | (intro h; cases h)) encodes'⟩

/-- RFC 2236 2, 3, 6: `write_igmp_packet` writes the packet of the message for a group a host
reports when `out` holds it, and otherwise nothing. -/
theorem write_igmp_packet_spec (src : U32) (kind : igmp.Kind) (notQuery : kind ≠ .Query)
    (group : U32) (out : Slice U8) :
    ∃ r, multicast.write_igmp_packet src kind group out = ok r ∧
      match r.1 with
      | some n => igmpReportableGroup group.bv ∧ 32 ≤ out.length ∧ n.val = 32 ∧
          PacketWritten (igmpPacket (igmpKindOf kind) src (igmpTo kind group) group) out r.2
      | none => r.2 = out ∧ (¬ igmpReportableGroup group.bv ∨ out.length < 32) := by
  have hlen : out.val.length = out.length := rfl
  obtain ⟨b, hb, iff⟩ := is_reportable_group4_rfc group
  cases b with
  | false =>
    refine ⟨(none, out), ?_, rfl, .inl fun yes => by cases iff.mpr yes⟩
    unfold multicast.write_igmp_packet
    simp only [hb, bind_ok, Bool.false_eq_true, ↓reduceIte]
  | true =>
  by_cases short : Slice.len out < 32#usize
  · refine ⟨(none, out), ?_, rfl, .inr (by scalar_tac)⟩
    unfold multicast.write_igmp_packet
    simp only [hb, bind_ok, ↓reduceIte, IpEffect.multicast_IGMP_PACKET_LEN_eq, short]
  have room : 32 ≤ out.length := by scalar_tac
  obtain ⟨p1, b1, r1, q1⟩ := slice_range_mut_ok out { start := 24#usize, «end» := 32#usize }
    (by simp) (by simpa using room)
  obtain ⟨m, r2, lm, -, octets⟩ := igmp_message_written kind notQuery group p1
    (by rw [q1.length_eq]; rfl)
  have v3 : (b1 m).val = wr out.val 24 m.val := by
    rw [q1.back_eq]; exact setSlice_wr _ _ _ (by simp only []; simp; omega)
  have l3 : (b1 m).val.length = out.length := by rw [v3, wr_length _ _ _ (by omega)]
  obtain ⟨p4, b4, r4, q4⟩ := slice_to_mut_ok (b1 m) { «end» := 24#usize }
    (by show 24 ≤ (b1 m).val.length; omega)
  have l4 : p4.length = 24 := by rw [q4.length_eq]; rfl
  obtain ⟨hd, r5, v5⟩ := write_igmp_header_val src (igmpTo kind group) p4 (by omega)
  rw [List.drop_eq_nil_of_le (by show p4.length ≤ 24; omega), List.append_nil] at v5
  have lh : hd.val.length = 24 := by rw [v5]; rfl
  have v6 : (b4 hd).val = (hd.val ++ m.val) ++ out.val.drop 32 := by
    rw [q4.back_eq, setSlice_wr _ _ _ (by omega), v3]
    have front : (out.val.take 24).length = 24 := by simp; omega
    unfold wr
    rw [lh, lm, List.take_zero, List.nil_append, List.append_assoc (out.val.take 24),
      Nat.zero_add, List.drop_left' front, List.append_assoc]
  have both : (hd.val ++ m.val).length = 32 := by rw [List.length_append, lh, lm]
  refine ⟨(some 32#usize, b4 hd), ?_, iff.mp rfl, room, rfl, ?_, ?_, ?_⟩
  · unfold multicast.write_igmp_packet
    simp only [hb, bind_ok, ↓reduceIte, IpEffect.multicast_IGMP_PACKET_LEN_eq, short, IpEffect.multicast_IGMP_IPV4_HEADER_eq, r1, r2,
      Std.uncurry_apply_pair]
    cases kind <;> simp only [igmpTo] at r5 <;>
      simp only [r4, r5, bind_ok, Std.uncurry_apply_pair]
  · show (b4 hd).val.length = _
    rw [v6, List.length_append, both, List.length_drop]; omega
  · rw [igmpPacket_length, v6, List.take_left' both, wire_append, v5, octets, igmpPacket_eq]
  · rw [igmpPacket_length, v6, List.drop_left' both]

end IpLayerMulticast

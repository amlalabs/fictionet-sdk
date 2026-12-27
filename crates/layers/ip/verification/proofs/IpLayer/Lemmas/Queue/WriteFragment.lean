import IpLayer.Inv.OwedMessage
import IpLayer.Lemmas.V4.Base.Taken
import IpLayer.Lemmas.WireMut
import IpLayer.Lemmas.SpecFields.WireFacts
import IpLayer.Effect.Constants
import Ipv4WriteFrag
import Ipv6Walk.Octets
import Ipv6Write
import IpLayer.Top.HeaderSizes

/-! # `icmp::write_fragment` writes the next fragment of an owed message -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip

set_option autoImplicit false

namespace IpLayerQueue

/-- An octet on the wire is its number in one octet. -/
theorem wire_one (a : U8) : wire [a] = natBytes 1 a.val := by
  simpa [beNat, byteAt, toNat_ofBitVec] using (beNat_of_wire_length (wire [a]) 1 rfl).symm

/-- Two octets on the wire are the number they stand for, high octet first. -/
theorem wire_two (a b : U8) : wire [a, b] = natBytes 2 (a.val * 256 + b.val) := by
  simpa [beNat, byteAt, toNat_ofBitVec, List.range_succ] using (beNat_of_wire_length (wire [a, b]) 2 rfl).symm

theorem wire_beBytes (n x : Nat) : wire (Wire.beBytes n x) = natBytes n x := (IcmpChecksum.natBytes_wire n x).symm

/-- The data of a fragment is copied behind the room of its headers. -/
theorem copy_fragment (whole out : Slice U8) (front start stop : Usize) (ordered : start.val ≤ stop.val)
    (inside : stop.val ≤ whole.length) (room : out.length = front.val + (stop.val - start.val)) :
    ∃ part back piece copied,
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out { start := front } =
        ok (part, back) ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) whole
        { start := start, «end» := stop } = ok piece ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 part piece = ok copied ∧
      (back copied).length = out.length ∧
      (back copied).val.drop front.val = (whole.val.drop start.val).take (stop.val - start.val) := by
  obtain ⟨part, back, cut, window⟩ := slice_from_mut_ok out { start := front } (by simp only; omega)
  obtain ⟨piece, read, octets, long⟩ : ∃ piece, core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeUsizeSlice U8) whole { start := start, «end» := stop } = ok piece ∧
      piece.val = (whole.val.drop start.val).take (stop.val - start.val) ∧ piece.length = stop.val - start.val := by
    refine ok_of_spec (P := fun piece => _ ∧ _) ?_
    step as ⟨piece, octets, long⟩
    exact ⟨by rw [octets, List.slice], long⟩
  have fits : part.length = piece.length := by rw [window.length_eq, long]; simp only; omega
  obtain ⟨_, copy, same⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 part piece fits)
  rw [same] at copy
  have whole_back : (back piece).val = out.val.take front.val ++ piece.val := by
    rw [window.back_eq, Ipv4Write.setSlice_wr _ _ _ (by simp only [Slice.length] at *; omega), Ipv4Write.wr,
      List.drop_of_length_le (by simp only [Slice.length] at *; omega), List.append_nil]
  refine ⟨part, back, piece, piece, cut, read, copy, ?_, ?_⟩
  · simp only [Slice.length, whole_back, List.length_append, List.length_take] at *
    omega
  · rw [whole_back, List.drop_left' (by simp only [Slice.length, List.length_take] at *; omega), octets]

theorem header4_val : v4.HEADER.val = 20 := by
  rw [IpEffect.v4_HEADER_eq]
  rfl

/-- The next fragment of an owed IPv4 datagram: its header, the headers in front of its data, and the data. -/
theorem next_fragment4 {m : icmp.Message} {a} (hop : m.hop = .V4 a) (gone : 20 + m.gone.val ≤ m.len.val) :
    ∃ data, icmp.Message.next_fragment m = ok (v4.HEADER, v4.HEADER, data) ∧
      data.val = min (m.len.val - 20 - m.gone.val) m.piece.val := by
  obtain ⟨data, run, data_val⟩ := ok_of_spec (Usize.sub_spec (x := m.len) (y := v4.HEADER) (by rw [header4_val]; omega))
  obtain ⟨left, left_run, left_val⟩ :=
      ok_of_spec (Usize.sub_spec (x := data) (y := m.gone) (by rw [header4_val] at data_val; omega))
  simp only [icmp.Message.next_fragment, hop, bind_ok, uncurry_apply_pair, run, left_run]
  rw [header4_val] at data_val
  split
  · exact ⟨left, rfl, by scalar_tac⟩
  · exact ⟨m.piece, rfl, by scalar_tac⟩

/-- The header `ipv4::write_fragment` writes, on the wire, from the numbers in its fields. -/
theorem header4_wire {whole : Slice U8} {h : fictionet_proto_ip.ipv4.Header} (read : IpLayerV4.TakenPost whole h)
    {t1 t0 i1 i0 f1 f0 : U8} {S D : List U8} {offset length : Nat} (total : t1.val * 256 + t0.val = 20 + length)
    (identification : i1.val * 256 + i0.val = h.identification.val)
    (flags : f1.val * 256 + f0.val =
      (if 20 + offset + length < (wire whole.val).length then 8192 else 0) + offset / 8)
    (lS : S.length = 4) (lD : D.length = 4) (source : beNat (wire S) 0 4 = h.source.val)
    (destination : beNat (wire D) 0 4 = h.destination.val) (c1 c0 : U8) :
    wire (Ipv4Encode.hdrList 69#u8 h.tos t1 t0 i1 i0 f1 f0 h.ttl h.protocol c1 c0 S D []) =
      fragmentHeader4 (wire whole.val) offset length (c1.val * 256 + c0.val) := by
  have cut : Ipv4Encode.hdrList 69#u8 h.tos t1 t0 i1 i0 f1 f0 h.ttl h.protocol c1 c0 S D [] =
      [69#u8] ++ [h.tos] ++ [t1, t0] ++ [i1, i0] ++ [f1, f0] ++ [h.ttl] ++ [h.protocol] ++ [c1, c0] ++ S ++ D := by
    simp only [Ipv4Encode.hdrList, List.cons_append, List.nil_append, List.append_nil]
  have source' := beNat_of_wire_length (wire S) 4 (by simpa using lS)
  have destination' := beNat_of_wire_length (wire D) 4 (by simpa using lD)
  rw [source, read.source_eq] at source'
  rw [destination, read.destination_eq] at destination'
  rw [cut]
  simp only [wire_append, wire_one, wire_two, total, identification, flags, ← source', ← destination', fragmentHeader4,
    read.tos_eq, read.identification_eq, read.ttl_eq, read.protocol_eq]
  rfl

/-- `write_fragment` writes the next fragment of an owed IPv4 datagram. -/
theorem write_fragment4 {m : icmp.Message} {a} {whole out : Slice U8} {h : fictionet_proto_ip.ipv4.Header}
    (hop : m.hop = .V4 a) (taken : v4.taken whole = ok (some h)) (long : whole.length = m.len.val)
    (most : m.len.val ≤ 65535) (gone : 20 + m.gone.val < m.len.val) (piece8 : m.piece.val % 8 = 0)
    (room : out.length = 20 + min (m.len.val - 20 - m.gone.val) m.piece.val) :
    ∃ r, icmp.write_fragment m whole out = ok r ∧
      wire r.val = fragment4 (wire whole.val) m.gone.val (min (m.len.val - 20 - m.gone.val) m.piece.val) := by
  obtain ⟨data, next, size⟩ := next_fragment4 hop gone.le
  have read : IpLayerV4.TakenPost whole h := by
    obtain ⟨_, run, post⟩ := ok_of_spec (IpLayerV4.taken_spec whole)
    rw [taken, ok.injEq] at run
    subst run
    exact post
  have bound := Slice.length_ineq whole
  have header := header4_val
  obtain ⟨start, start_run, start_val⟩ := ok_of_spec (Usize.add_spec (x := v4.HEADER) (y := m.gone) (by scalar_tac))
  obtain ⟨stop, stop_run, stop_val⟩ := ok_of_spec (Usize.add_spec (x := start) (y := data) (by scalar_tac))
  obtain ⟨offset, offset_run, offset_val⟩ := ok_of_spec (Usize.div_spec m.gone (y := 8#usize) (by decide))
  obtain ⟨part, back, piece, copied, cut, get, copy, same, behind⟩ :=
    copy_fragment whole out v4.HEADER start stop (by omega) (by scalar_tac) (by scalar_tac)
  have offset16 : (UScalar.cast .U16 offset : U16).val = m.gone.val / 8 := by
    rw [UScalar.cast_val_eq, offset_val]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  obtain ⟨⟨done, r⟩, wrote, -, -, t1, t0, i1, i0, f1, f0, c0, c1, S, D, octets, total, identification, flags, lS, lD,
      source, destination, checksum⟩ := ok_of_spec (Ipv4WriteFrag.write_fragment_spec (back copied)
    { tos := h.tos, identification := h.identification, dont_fragment := false, ttl := h.ttl, protocol := h.protocol,
      source := h.source, destination := h.destination } (stop < m.len) (UScalar.cast .U16 offset)
    ⟨by omega, by omega, by omega, fun more => by simp at more; scalar_tac, by simp⟩)
  refine ⟨r, ?_, ?_⟩
  · simp only [icmp.write_fragment, next, bind_ok, uncurry_apply_pair, start_run, cut, stop_run, get, copy, offset_run,
      lift, taken, wrote]
  · have more : f1.val * 256 + f0.val =
        (if 20 + m.gone.val + data.val < (wire whole.val).length then 8192 else 0) + m.gone.val / 8 := by
      rw [wire_length, show whole.val.length = m.len.val from long]
      simp only [flags, offset16, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, Nat.zero_add, UScalar.lt_equiv,
        stop_val, start_val, header]
    have written := header4_wire read (total.trans (by omega)) identification more lS lD source destination
    have zero := written 0#u8 0#u8
    rw [show (0#u8 : U8).val * 256 + (0#u8 : U8).val = 0 by simp] at zero
    have sum : Wire.internetChecksum (toWire (fragmentHeader4 (wire whole.val) m.gone.val data.val 0)) =
        c0.val * 256 + c1.val := by
      rw [← zero]
      exact (congrArg _ (IcmpChecksum.toWire_wire _)).trans checksum.symm
    rw [show stop.val - start.val = data.val by omega, start_val, header] at behind
    rw [← size, fragment4, sum, ← written, octets, wire_append, behind, slice,
      ← wire_drop, ← wire_take]

theorem header6_val : v6.HEADER.val = 40 := by
  rw [IpLayerTop.v6_header_eq]
  rfl

theorem fragment_header_val : icmp.FRAGMENT_HEADER.val = 8 := by
  unfold icmp.FRAGMENT_HEADER
  rfl

/-- The next fragment of an owed IPv6 packet: its header, the headers in front of its data, and the data. -/
theorem next_fragment6 {m : icmp.Message} {a} (hop : m.hop = .V6 a) (gone : 40 + m.gone.val ≤ m.len.val) :
    ∃ front data, icmp.Message.next_fragment m = ok (v6.HEADER, front, data) ∧ front.val = 48 ∧
      data.val = min (m.len.val - 40 - m.gone.val) m.piece.val := by
  have header := header6_val
  have fragment := fragment_header_val
  obtain ⟨front, front_run, front_val⟩ :=
      ok_of_spec (Usize.add_spec (x := v6.HEADER) (y := icmp.FRAGMENT_HEADER) (by scalar_tac))
  obtain ⟨data, run, data_val⟩ := ok_of_spec (Usize.sub_spec (x := m.len) (y := v6.HEADER) (by omega))
  obtain ⟨left, left_run, left_val⟩ := ok_of_spec (Usize.sub_spec (x := data) (y := m.gone) (by omega))
  simp only [icmp.Message.next_fragment, hop, front_run, bind_ok, uncurry_apply_pair, run, left_run]
  split
  · exact ⟨front, left, rfl, by omega, by scalar_tac⟩
  · exact ⟨front, m.piece, rfl, by omega, by scalar_tac⟩

theorem slice_append (b : List UInt8) (i m n : Nat) : slice b i m ++ slice b (i + m) n = slice b i (m + n) := by
  rw [slice, slice, slice, List.take_add, List.drop_drop]

/-- The Fragment header `ipv6::fragment_octets` writes, on the wire. -/
theorem fragment_octets_wire (f : fictionet_proto_ip.ipv6.Fragment) (small : f.offset.val < 8192) :
    fictionet_proto_ip.ipv6.fragment_octets f ⦃ a => wire a.val = natBytes 1 f.next_header.val ++ natBytes 1 0 ++
      natBytes 2 (f.offset.val * 8 + if f.more then 1 else 0) ++ natBytes 4 f.identification.val ⦄ := by
  apply WP.spec_mono (Ipv6Write.ipv6_fragment_write f)
  rintro a ⟨eight, next, zero, offset, more, reserved, identification⟩
  change (wire a.val).length = 8 at eight
  have cut := fun i n inside => IpLayerWireFacts.slice_natBytes (wire a.val) i n inside
  have parts : wire a.val = slice (wire a.val) 0 1 ++ slice (wire a.val) 1 1 ++ slice (wire a.val) 2 2 ++
      slice (wire a.val) 4 4 := by
    rw [slice_append, slice_append, slice_append, slice, List.drop_zero, List.take_of_length_le eight.le]
  have flag : be16 (wire a.val) 2 = f.offset.val * 8 + if f.more then 1 else 0 := by
    have bit : be16 (wire a.val) 2 % 2 = if f.more then 1 else 0 := by
      cases set : f.more <;> rw [set] at more
      · exact (Nat.mod_two_ne_one.mp (of_decide_eq_false more))
      · exact of_decide_eq_true more
    change be16 (wire a.val) 2 / 8 = _ at offset
    change be16 (wire a.val) 2 / 2 % 4 = _ at reserved
    omega
  rw [parts, cut 0 1 (by omega), cut 1 1 (by omega), cut 2 2 (by omega), cut 4 4 (by omega)]
  rw [be16] at flag
  rw [flag]
  have one : ∀ i, beNat (wire a.val) i 1 = byteAt (wire a.val) i := fun i => by simp [beNat]
  rw [one, one, show byteAt (wire a.val) 0 = _ from next, show byteAt (wire a.val) 1 = _ from zero,
    show beNat (wire a.val) 4 4 = _ from identification]

/-- `write_fragment` writes the next fragment of an owed IPv6 packet. -/
theorem write_fragment6 {m : icmp.Message} {a} {whole out : Slice U8} {f : fictionet_proto_ip.ipv6.Fixed}
    (hop : m.hop = .V6 a) (not4 : v4.taken whole = ok none) (fixed : fictionet_proto_ip.ipv6.fixed whole = ok (some f))
    (long : whole.length = m.len.val) (most : m.len.val ≤ 65575) (gone : 40 + m.gone.val < m.len.val)
    (room : out.length = 48 + min (m.len.val - 40 - m.gone.val) m.piece.val) (small : out.length ≤ 65575) :
    ∃ r, icmp.write_fragment m whole out = ok r ∧
      wire r.val = fragment6 (wire whole.val) m.identification.val m.gone.val
        (min (m.len.val - 40 - m.gone.val) m.piece.val) := by
  obtain ⟨front, data, next, front_val, size⟩ := next_fragment6 hop gone.le
  have header := header6_val
  obtain ⟨_, run, read⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C whole)
  rw [fixed, ok.injEq] at run
  subst run
  obtain ⟨-, -, -, next_header, hop_limit, source, destination⟩ := read
  have bound := Slice.length_ineq whole
  obtain ⟨start, start_run, start_val⟩ := ok_of_spec (Usize.add_spec (x := v6.HEADER) (y := m.gone) (by scalar_tac))
  obtain ⟨stop, stop_run, stop_val⟩ := ok_of_spec (Usize.add_spec (x := start) (y := data) (by scalar_tac))
  obtain ⟨offset, offset_run, offset_val⟩ := ok_of_spec (Usize.div_spec m.gone (y := 8#usize) (by decide))
  obtain ⟨part, back, piece, copied, cut, get, copy, same, behind⟩ :=
    copy_fragment whole out front start stop (by omega) (by scalar_tac) (by scalar_tac)
  have offset16 : (UScalar.cast .U16 offset : U16).val = m.gone.val / 8 := by
    rw [UScalar.cast_val_eq, offset_val]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  obtain ⟨⟨done, written⟩, wrote, -, written_length, octets⟩ := ok_of_spec (Ipv6Write.ipv6_write_ok (back copied)
    { traffic_class := 0#u8, flow_label := 0#u32, next_header := fictionet_proto_ip.ipv6.FRAGMENT,
      hop_limit := f.hop_limit, source := f.source, destination := f.destination }
    (by omega) (by omega) (by simp))
  dsimp only at written_length octets
  obtain ⟨fields, fields_run, fields_wire⟩ := ok_of_spec (fragment_octets_wire
    { next_header := f.next_header, offset := UScalar.cast .U16 offset, more := stop < m.len,
      identification := m.identification } (by simp only [offset16]; omega))
  obtain ⟨room6, back6, cut6, window⟩ := slice_range_mut_ok written { start := v6.HEADER, «end» := front }
    (by simp only; omega) (by simp only; omega)
  have fits : room6.length = (Array.to_slice fields).length := by
    rw [window.length_eq, Array.length_to_slice]
    scalar_tac
  obtain ⟨_, copy6, same6⟩ :=
    ok_of_spec (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 room6 (Array.to_slice fields) fits)
  rw [same6] at copy6
  refine ⟨back6 (Array.to_slice fields), ?_, ?_⟩
  · simp only [icmp.write_fragment, next, bind_ok, uncurry_apply_pair, start_run, cut, stop_run, get, copy, offset_run,
      lift, not4, fixed, wrote, cut6, fields_run, copy6]
  · rw [front_val, show stop.val - start.val = data.val by omega, start_val, header] at behind
    have octets6 : (Array.to_slice fields).val = fields.val := by simp [Array.to_slice]
    have eight : (Array.to_slice fields).val.length = 8 := by simp [octets6]
    have next_two : wire [fictionet_proto_ip.ipv6.FRAGMENT, f.hop_limit] =
        natBytes 1 44 ++ natBytes 1 (v6HopLimit (wire whole.val)) := by
      rw [show v6HopLimit (wire whole.val) = _ from hop_limit.symm, ← wire_one, ProtoIp.ipv6_FRAGMENT_eq]
      exact congrArg (· ++ wire [f.hop_limit]) (wire_one 44#u8)
    have fragment : wire (Array.to_slice fields).val = natBytes 1 (v6NextHeader (wire whole.val)) ++ natBytes 1 0 ++
        natBytes 2 (m.gone.val / 8 * 8 + if 40 + m.gone.val + data.val < (wire whole.val).length then 1 else 0) ++
        natBytes 4 m.identification.val := by
      rw [octets6, fields_wire, wire_length, show whole.val.length = m.len.val from long,
        show v6NextHeader (wire whole.val) = _ from next_header.symm]
      simp only [offset16, decide_eq_true_eq, UScalar.lt_equiv, stop_val, start_val, header]
    rw [window.back_eq, show (_ : Usize).val = 40 from header, Ipv4Write.setSlice_wr _ _ _ (by
      rw [eight]
      simp only [Slice.length] at *
      omega), Ipv4Write.wr, octets, eight, List.take_left' (by simp), ← List.drop_drop, List.drop_left' (by simp),
      List.drop_drop, behind, ← size, fragment6, slice, ← wire_drop, ← wire_take]
    simp only [wire_append, wire_beBytes, next_two, fragment, source, destination, ← List.append_assoc]
    rw [show (back copied).length - 40 = 8 + data.val by omega]
    rfl

end IpLayerQueue

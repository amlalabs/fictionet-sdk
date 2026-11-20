import LinkArpHeader
import Library

open Aeneas Aeneas.Std Result
open fictionet_proto_link Wire LinkPz

namespace LinkArpDecode

theorem header_spec (sl : Slice U8) :
    arp.header sl = ok (if sl.val.length < 8 then .Err .Truncated
      else .Ok (LinkArpHeader.headerValue sl.val)) := by
  unfold arp.header
  rw [LinkArpHeader.read_spec]
  by_cases h8 : sl.val.length < 8 <;> simp [h8]

#print axioms header_spec

def packetOf (bytes : Bytes) (p : arp.Decoded) : Link.Arp.Packet :=
  { hrd := (num16 p.header.hardware).val
    pro := (num16 p.header.protocol).val
    op := (num16 p.header.operation).val
    sha := ((bytes.drop p.sender_hardware.start.val).take
      (p.sender_hardware.end.val - p.sender_hardware.start.val)).map Link.ofWire
    spa := ((bytes.drop p.sender_protocol.start.val).take
      (p.sender_protocol.end.val - p.sender_protocol.start.val)).map Link.ofWire
    tha := ((bytes.drop p.target_hardware.start.val).take
      (p.target_hardware.end.val - p.target_hardware.start.val)).map Link.ofWire
    tpa := ((bytes.drop p.target_protocol.start.val).take
      (p.target_protocol.end.val - p.target_protocol.start.val)).map Link.ofWire }

def outcomeOf (bytes : Bytes) : core.result.Result arp.Decoded arp.Error → Except Link.Arp.Error Link.Arp.Packet
  | .Ok p => .ok (packetOf bytes p)
  | .Err .Truncated => .error .truncated

theorem decode_after_header (sl : Slice U8) (h : arp.Header)
    (hh : arp.header sl = ok (.Ok h)) :
    ∃ out, arp.decode sl = ok out ∧ outcomeOf sl.val out =
      if sl.val.length < 8 + 2 * h.hardware_len.val + 2 * h.protocol_len.val then
        .error .truncated
      else .ok {
        hrd := (num16 h.hardware).val, pro := (num16 h.protocol).val, op := (num16 h.operation).val,
        sha := (sl.val.drop 8 |>.take h.hardware_len.val).map Link.ofWire,
        spa := (sl.val.drop (8 + h.hardware_len.val) |>.take h.protocol_len.val).map Link.ofWire,
        tha := (sl.val.drop (8 + h.hardware_len.val + h.protocol_len.val) |>.take h.hardware_len.val).map Link.ofWire,
        tpa := (sl.val.drop (8 + 2 * h.hardware_len.val + h.protocol_len.val) |>.take h.protocol_len.val).map Link.ofWire } := by
  let hw := UScalar.cast .Usize h.hardware_len
  let pr := UScalar.cast .Usize h.protocol_len
  have hv : hw.val = h.hardware_len.val := by simp [hw]
  have pv : pr.val = h.protocol_len.val := by simp [pr]
  have hm : 1028 ≤ Usize.max := by scalar_tac
  have hhw : h.hardware_len.val ≤ 255 := by scalar_tac
  have hpr : h.protocol_len.val ≤ 255 := by scalar_tac
  obtain ⟨sp, hsp, hspv⟩ := Library.ok_of_spec (Usize.add_spec (x := 8#usize) (y := hw) (by scalar_tac))
  obtain ⟨th, hth, hthv⟩ := Library.ok_of_spec (Usize.add_spec (x := sp) (y := pr) (by scalar_tac))
  obtain ⟨tp, htp, htpv⟩ := Library.ok_of_spec (Usize.add_spec (x := th) (y := hw) (by scalar_tac))
  obtain ⟨fin, hfin, hfinv⟩ := Library.ok_of_spec (Usize.add_spec (x := tp) (y := pr) (by scalar_tac))
  have hs : sp.val = 8 + h.hardware_len.val := by scalar_tac
  have ht : th.val = 8 + h.hardware_len.val + h.protocol_len.val := by scalar_tac
  have hp : tp.val = 8 + 2 * h.hardware_len.val + h.protocol_len.val := by scalar_tac
  have hf : fin.val = 8 + 2 * h.hardware_len.val + 2 * h.protocol_len.val := by scalar_tac
  dsimp only [hw, pr] at hsp hth htp hfin
  simp only [arp.decode, hh, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, lift,
    hsp, hth, htp, hfin]
  by_cases hc : sl.val.length < fin.val
  · refine ⟨.Err .Truncated, ?_, ?_⟩
    · simp [hc]
    · simp [outcomeOf, hc, ← hf]
  · refine ⟨.Ok ⟨h, ⟨8#usize, sp⟩, ⟨sp, th⟩, ⟨th, tp⟩, ⟨tp, fin⟩⟩, ?_, ?_⟩
    · simp [hc]
    · simp only [outcomeOf, ite_eq_right (show ¬ sl.val.length < 8 + 2 * h.hardware_len.val +
        2 * h.protocol_len.val by omega), packetOf]
      simp only [hs, ht, hp, hf]
      congr <;> omega

#print axioms decode_after_header

theorem header_meaning (l : Bytes) :
    (num16 (LinkArpHeader.headerValue l).hardware).val = Link.be16At (l.map Link.ofWire) 0 ∧
    (num16 (LinkArpHeader.headerValue l).protocol).val = Link.be16At (l.map Link.ofWire) 2 ∧
    (num16 (LinkArpHeader.headerValue l).operation).val = Link.be16At (l.map Link.ofWire) 6 ∧
    (LinkArpHeader.headerValue l).hardware_len.val = Link.byteAt (l.map Link.ofWire) 4 ∧
    (LinkArpHeader.headerValue l).protocol_len.val = Link.byteAt (l.map Link.ofWire) 5 := by
  have h0 := be16_at l 0
  have h2 := be16_at l 2
  have h6 := be16_at l 6
  exact ⟨h0, h2, h6, getElem!_val l 4, getElem!_val l 5⟩

/-- The complete ARP decoder, including all refusals, against RFC 826's
generic wire format. The abstraction only reads the returned spans. -/
theorem arpDecode (sl : Slice U8) :
    ∃ out, arp.decode sl = ok out ∧ outcomeOf sl.val out = Link.Arp.decode (sl.val.map Link.ofWire) := by
  by_cases h8 : sl.val.length < 8
  · refine ⟨.Err .Truncated, ?_, ?_⟩
    · simp [arp.decode, header_spec, h8, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · simp [outcomeOf, Link.Arp.decode, h8]
  · have hh : arp.header sl = ok (.Ok (LinkArpHeader.headerValue sl.val)) := by
      simpa [h8] using header_spec sl
    obtain ⟨out, ho, hm⟩ := decode_after_header sl _ hh
    refine ⟨out, ho, ?_⟩
    rw [hm]
    obtain ⟨hw, pr, op, hl, pl⟩ := header_meaning sl.val
    simp only [hw, pr, op, hl, pl, Link.Arp.decode, List.length_map, h8, ↓reduceIte]
    simp [Link.slice, List.map_drop, List.map_take]

#print axioms arpDecode

end LinkArpDecode

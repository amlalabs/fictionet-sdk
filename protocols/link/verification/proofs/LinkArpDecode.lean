import LinkArpHeader
import LinkWire
import CodecMeaning.Pull

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_link CodecInputProofs Wire CodecMeaning

namespace LinkArpDecode

local notation "HeaderLayout" =>
  arp.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe1SeqPutUintBe1PutUintBe2Flaw

theorem header_spec (sl : Slice U8) :
    arp.header sl = ok (if sl.val.length < 8 then .Err .Truncated
      else .Ok (LinkArpHeader.headerValue sl.val)) := by
  unfold arp.header
  by_cases h8 : sl.val.length < 8
  · have hlt : Slice.len sl < 8#usize := h8
    simp [hlt, h8]
  · have hn : ¬ Slice.len sl < 8#usize := h8
    simp only [hn, ↓reduceIte, h8]
    obtain ⟨s, hs⟩ : ∃ s, (HeaderLayout).parser = ok s := by
      refine ⟨⟨0#usize, 0#usize, 0#usize, 0#usize, LinkArpHeader.nothing,
        (CodecMeaning.Parts.uintStart U16 2#usize,
          CodecMeaning.Parts.uintStart U16 2#usize,
          CodecMeaning.Parts.uintStart U8 1#usize,
          CodecMeaning.Parts.uintStart U8 1#usize,
          CodecMeaning.Parts.uintStart U16 2#usize, ()), none⟩, ?_⟩
      show layout.Record.new _ = _
      unfold layout.Record.new
      rw [LinkArpHeader.header_parts, bind_ok]
      erw [LinkArpHeader.header_shape.nothing]
      simp only [bind_ok]
    have hs' : arp.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe1SeqPutUintBe1PutUintBe2Flaw.parser = ok s := hs
    rw [hs', bind_ok]
    have hp : fictionet_core.piece.Piece.new parse.Borrowed.Insts.CoreConvertAsRefSliceU8 sl =
        ok ⟨sl, 0#usize, Slice.len sl⟩ := by
      simp [fictionet_core.piece.Piece.new, parse.Borrowed.Insts.CoreConvertAsRefSliceU8.as_ref]
    rw [hp, bind_ok]
    have hr := LinkArpHeader.header_reads s hs
    have hfifo := piece_fifo (fun s : Slice U8 => s)
      parse.Borrowed.Insts.CoreConvertAsRefSliceU8 (fun _ => rfl)
    obtain ⟨tick, s1, i1, hpull, -, hfeed⟩ := (layoutParser HeaderLayout).pull_from hr.lawful
      .start _ _ _ hfifo (0#u64) ⟨sl, 0#usize, Slice.len sl⟩ ⟨by simp, by simp⟩
    have hstep : layout.Record.Insts.Fictionet_coreSMU8.step
        arp.Header.Insts.Fictionet_codecLayoutFieldsFlawSeenParts
        (fictionet_core.piece.Piece.Insts.Fictionet_coreSourceU8
          parse.Borrowed.Insts.CoreConvertAsRefSliceU8) s 0#u64 ⟨sl, 0#usize, Slice.len sl⟩ =
        ok (tick, s1, i1) := hpull
    rw [hstep, bind_ok]
    have hheld : pieceHeld (fun s : Slice U8 => s) ⟨sl, 0#usize, Slice.len sl⟩ = sl.val := by
      simp [pieceHeld, List.slice]
    rw [hheld] at hfeed
    have hm := hr.meets sl.val
    simp only [LinkArpHeader.headerReads, show 8 ≤ sl.val.length by omega, ↓reduceIte] at hm
    obtain ⟨-, s1', s2, hf', -, hnext⟩ := hm
    have he : s1 = s1' := (Prod.mk.inj (hfeed.symm.trans hf')).1
    subst he
    have hnext' : layout.Record.Insts.Fictionet_coreSourceResultFedClause0_Error.next
        arp.Header.Insts.Fictionet_codecLayoutFieldsFlawSeenParts s1 =
        ok (some (.Ok (.Last (LinkArpHeader.headerValue sl.val))), s2) := hnext
    simp [hnext']

#print axioms header_spec

def packetOf (bytes : Bytes) (p : arp.Decoded) : Link.Arp.Packet :=
  { hrd := p.header.hardware.val
    pro := p.header.protocol.val
    op := p.header.operation.val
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
        hrd := h.hardware.val, pro := h.protocol.val, op := h.operation.val,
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

theorem header_meaning (l : Bytes) (h8 : 8 ≤ l.length) :
    (LinkArpHeader.headerValue l).hardware.val = Link.be16At (l.map Link.ofWire) 0 ∧
    (LinkArpHeader.headerValue l).protocol.val = Link.be16At (l.map Link.ofWire) 2 ∧
    (LinkArpHeader.headerValue l).operation.val = Link.be16At (l.map Link.ofWire) 6 ∧
    (LinkArpHeader.headerValue l).hardware_len.val = Link.byteAt (l.map Link.ofWire) 4 ∧
    (LinkArpHeader.headerValue l).protocol_len.val = Link.byteAt (l.map Link.ofWire) 5 := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rest, rfl⟩ :
      ∃ b0 b1 b2 b3 b4 b5 b6 b7 rest,
        l = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest := by
    match l, h8 with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, _ =>
      exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  have hn : ∀ x y : U8, x.val * 256 + y.val < 65536 := by
    intro x y
    have := val_lt x
    have := val_lt y
    omega
  simp [LinkArpHeader.headerValue, LinkArpHeader.num, beNat, uintOf_val,
    UScalarTy.numBits, Link.be16At, Link.byteAt, LinkWire.ofWire_nat,
    Nat.mod_eq_of_lt (val_lt _), Nat.mod_eq_of_lt (hn _ _)]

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
    obtain ⟨hw, pr, op, hl, pl⟩ := header_meaning sl.val (by omega)
    simp only [hw, pr, op, hl, pl, Link.Arp.decode, List.length_map, h8, ↓reduceIte]
    simp [Link.slice, List.map_drop, List.map_take]

#print axioms arpDecode

end LinkArpDecode

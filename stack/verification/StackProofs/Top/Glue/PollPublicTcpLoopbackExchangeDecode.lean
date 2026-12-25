import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeSynTx
import TcpLayer.Lemmas.Calls.TakeSegSpec.Decode

/-! # Bare-IP loopback TCP wire-decode helpers

Provides:
1. `loopback_decode_encoded_tcp_segment`: reusable inversion of
   `TcpProtoSpec.WireRoundTrip.encode` through `segment.decode_received`.
2. `loopback_syn_decode_and_seg`: concrete decode, option extraction,
   `arrive.seg_of`, and byte-13 SYN-flag witness for the 32-byte loopback SYN
   emitted by the first poll. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private theorem u8_eq_of_flags_ofNat_eq {a b : U8}
    (h : TcpProtoSpec.Flags.ofNat a.val = TcpProtoSpec.Flags.ofNat b.val) : a = b := by
  apply UScalar.eq_of_val_eq
  apply Nat.eq_of_testBit_eq
  intro k
  have h0 : a.val.testBit 0 = b.val.testBit 0 := congrArg TcpProtoSpec.Flags.fin h
  have h1 : a.val.testBit 1 = b.val.testBit 1 := congrArg TcpProtoSpec.Flags.syn h
  have h2 : a.val.testBit 2 = b.val.testBit 2 := congrArg TcpProtoSpec.Flags.rst h
  have h3 : a.val.testBit 3 = b.val.testBit 3 := congrArg TcpProtoSpec.Flags.psh h
  have h4 : a.val.testBit 4 = b.val.testBit 4 := congrArg TcpProtoSpec.Flags.ack h
  have h5 : a.val.testBit 5 = b.val.testBit 5 := congrArg TcpProtoSpec.Flags.urg h
  have h6 : a.val.testBit 6 = b.val.testBit 6 := congrArg TcpProtoSpec.Flags.ece h
  have h7 : a.val.testBit 7 = b.val.testBit 7 := congrArg TcpProtoSpec.Flags.cwr h
  have ha : a.val < 2 ^ 8 := a.hBounds
  have hb : b.val < 2 ^ 8 := b.hBounds
  match k with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => exact h5
  | 6 => exact h6
  | 7 => exact h7
  | n + 8 =>
    rw [Nat.testBit_lt_two_pow (by have : (2 : Nat) ^ 8 ≤ 2 ^ (n + 8) := Nat.pow_le_pow_right (by omega) (by omega); omega),
      Nat.testBit_lt_two_pow (by have : (2 : Nat) ^ 8 ≤ 2 ^ (n + 8) := Nat.pow_le_pow_right (by omega) (by omega); omega)]

private theorem not_hasError_of_decode_ok (net : TcpProtoSpec.Network) (bs : TcpProtoSpec.Bytes)
    (seg : TcpProtoSpec.Segment) (hd : TcpProtoSpec.decode net bs = .ok seg)
    (e : TcpProtoSpec.DecodeError) : ¬ TcpProtoSpec.HasError net bs e := by
  obtain ⟨h1, h2, h3, h4, h5, os, hos, _⟩ := (TcpProtoSpec.Wire.decode_ok_iff net bs seg).1 hd
  intro he
  cases e with
  | tooShort =>
    unfold TcpProtoSpec.HasError at he; omega
  | tooLong =>
    unfold TcpProtoSpec.HasError at he; omega
  | dataOffsetTooSmall =>
    unfold TcpProtoSpec.HasError at he; omega
  | dataOffsetBeyondSegment =>
    unfold TcpProtoSpec.HasError at he; omega
  | badChecksum =>
    unfold TcpProtoSpec.HasError at he; rw [h5] at he; cases he.2
  | _ =>
    unfold TcpProtoSpec.HasError at he; rw [hos] at he; cases he.2.2.2.2.2

/-- Reusable decode inversion: any slice whose bytes match `WireRoundTrip.encode`
decodes via `segment.decode_received` to the exact sent RFC header and option
representation. -/
theorem loopback_decode_encoded_tcp_segment (net : fictionet_proto_tcp.segment.Network)
    (segSpec : TcpProtoSpec.Segment) (bytes : Slice U8)
    (hEnc : TcpSegmentRfc.tb bytes.val =
      TcpProtoSpec.WireRoundTrip.encode (TcpSegmentRfc.netOf net) segSpec)
    (hOpt : TcpProtoSpec.WireRoundTrip.OptionsEncodable segSpec.options)
    (hLen : 20 + (TcpProtoSpec.WireRoundTrip.optionAreaOf segSpec.options).length +
      segSpec.data.length ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net)) :
    ∃ decoded : fictionet_proto_tcp.segment.Decoded,
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
      (TcpProtoSpec.WireRoundTrip.sent (TcpSegmentRfc.netOf net) segSpec).header =
        { srcPort := UInt16.ofNat decoded.fields.source_port.val
          dstPort := UInt16.ofNat decoded.fields.destination_port.val
          seq := UInt32.ofNat decoded.fields.sequence.val
          ack := UInt32.ofNat decoded.fields.acknowledgment.val
          dataOffset := decoded.fields.data_offset.val
          reserved := decoded.fields.reserved.val
          flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
          window := UInt16.ofNat decoded.fields.window.val
          checksum := UInt16.ofNat decoded.fields.checksum.val
          urgent := UInt16.ofNat decoded.fields.urgent.val } ∧
      TcpSegmentRfc.Rep decoded.options segSpec.options := by
  cases net with
  | V4 s d =>
    have hDecSpec : TcpProtoSpec.decode (TcpSegmentRfc.netOf (.V4 s d)) (TcpSegmentRfc.tb bytes.val) =
        .ok (TcpProtoSpec.WireRoundTrip.sent (TcpSegmentRfc.netOf (.V4 s d)) segSpec) := by
      rw [hEnc]
      exact TcpProtoSpec.WireRoundTrip.decode_encode (TcpSegmentRfc.netOf (.V4 s d)) segSpec hOpt hLen
    obtain ⟨r, hDec, _⟩ := TcpLayerCalls.decode_received_total_rfc (.V4 s d) bytes
    have hWithOpts := TcpLayerCalls.decode_received_rfc_with_options (.V4 s d) bytes r hDec
    cases r with
    | Err err =>
      obtain ⟨e, hDrop⟩ := hWithOpts
      exact (not_hasError_of_decode_ok _ _ _ hDecSpec e hDrop).elim
    | Ok decoded =>
      obtain ⟨seg, hAcc, hHdr, hRep⟩ := hWithOpts
      have hSegEq : seg = TcpProtoSpec.WireRoundTrip.sent (TcpSegmentRfc.netOf (.V4 s d)) segSpec :=
        (TcpProtoSpec.Wire.received_accept_iff_decode _ _ _ _ hDecSpec).1 hAcc
      rw [hSegEq] at hHdr hRep
      exact ⟨decoded, hDec, hHdr, hRep⟩
  | V6 s d =>
    have hDecSpec : TcpProtoSpec.decode (TcpSegmentRfc.netOf (.V6 s d)) (TcpSegmentRfc.tb bytes.val) =
        .ok (TcpProtoSpec.WireRoundTrip.sent (TcpSegmentRfc.netOf (.V6 s d)) segSpec) := by
      rw [hEnc]
      exact TcpProtoSpec.WireRoundTrip.decode_encode (TcpSegmentRfc.netOf (.V6 s d)) segSpec hOpt hLen
    obtain ⟨r, hDec, _⟩ := TcpLayerCalls.decode_received_total_rfc (.V6 s d) bytes
    have hWithOpts := TcpLayerCalls.decode_received_rfc_with_options (.V6 s d) bytes r hDec
    cases r with
    | Err err =>
      obtain ⟨e, hDrop⟩ := hWithOpts
      exact (not_hasError_of_decode_ok _ _ _ hDecSpec e hDrop).elim
    | Ok decoded =>
      obtain ⟨seg, hAcc, hHdr, hRep⟩ := hWithOpts
      have hSegEq : seg = TcpProtoSpec.WireRoundTrip.sent (TcpSegmentRfc.netOf (.V6 s d)) segSpec :=
        (TcpProtoSpec.Wire.received_accept_iff_decode _ _ _ _ hDecSpec).1 hAcc
      rw [hSegEq] at hHdr hRep
      exact ⟨decoded, hDec, hHdr, hRep⟩

private def synOptionList : List TcpProtoSpec.TcpOption :=
  [TcpProtoSpec.TcpOption.mss (UInt16.ofNat 1460),
   TcpProtoSpec.TcpOption.windowScale (UInt8.ofNat 0),
   TcpProtoSpec.TcpOption.sackPermitted]

private theorem loopback_syn_spec_options (serverPort clientPort : U16) (cliIss32 : U32) :
    (loopbackSynSpec serverPort clientPort cliIss32).options = synOptionList := by
  unfold loopbackSynSpec loopbackSynOutgoing TcpSegmentRfc.segOf TcpSegmentRfc.optsOf synOptionList
  simp

/-- Decoded SYN segment, `arrive.Seg`, and byte-13 SYN-flag witness for the
32-byte loopback SYN emitted by the first poll. -/
theorem loopback_syn_decode_and_seg (serverPort clientPort : U16) (cliIss32 : U32)
    (synBytes : Slice U8) (hLen32 : synBytes.length = 32)
    (hEnc : TcpSegmentRfc.tb synBytes.val =
      TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (loopbackSynSpec serverPort clientPort cliIss32)) :
    ∃ (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (b13 : U8),
      fictionet_proto_tcp.segment.decode_received
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) synBytes = ok (.Ok decoded) ∧
      decoded.fields.source_port = clientPort ∧
      decoded.fields.destination_port = serverPort ∧
      decoded.fields.sequence = cliIss32 ∧
      decoded.fields.acknowledgment = 0#u32 ∧
      decoded.fields.data_offset = 8#u8 ∧
      decoded.fields.flags = arrive.SYN ∧
      decoded.fields.window = 8192#u16 ∧
      decoded.options.mss = some 1460#u16 ∧
      decoded.options.window_scale = some 0#u8 ∧
      decoded.options.timestamps = none ∧
      decoded.options.sack_permitted = .Yes ∧
      arrive.seg_of decoded (Slice.len synBytes) = ok seg ∧
      seg.seq = cliIss32 ∧
      seg.ack = 0#u32 ∧
      seg.flags = arrive.SYN ∧
      seg.window = 8192#u16 ∧
      seg.text = 0#usize ∧
      seg.stamps = none ∧
      Slice.index_usize synBytes 13#usize = ok b13 ∧
      (b13 &&& arrive.SYN) ≠ 0#u8 := by
  let net := fictionet_proto_tcp.segment.Network.V4
    bareIpLoopbackCidr.address bareIpLoopbackCidr.address
  let synSpec := loopbackSynSpec serverPort clientPort cliIss32
  have hOptsEq : synSpec.options = synOptionList := loopback_syn_spec_options serverPort clientPort cliIss32
  have hOptArea : (TcpProtoSpec.WireRoundTrip.optionAreaOf synSpec.options).length = 12 := by
    rw [hOptsEq]; decide
  have hOptEnc : TcpProtoSpec.WireRoundTrip.OptionsEncodable synSpec.options := by
    refine ⟨?_, by rw [hOptArea]; omega⟩
    have hMem := TcpSegmentRfc.optsOf_encodable
      (loopbackSynOutgoing serverPort clientPort cliIss32).options
      (by change (0#u8 : U8).val ≤ 4; decide)
    intro x hx
    unfold synSpec loopbackSynSpec TcpSegmentRfc.segOf at hx
    rw [List.append_nil] at hx
    exact hMem x hx
  have hSpecLen : 20 + (TcpProtoSpec.WireRoundTrip.optionAreaOf synSpec.options).length +
      synSpec.data.length ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) := by
    rw [hOptArea]
    have hData0 : synSpec.data.length = 0 := rfl
    rw [hData0]
    unfold net TcpSegmentRfc.netOf TcpProtoSpec.maxSegmentLen
    decide
  obtain ⟨decoded, hDec, hHdr, hRep⟩ :=
    loopback_decode_encoded_tcp_segment net synSpec synBytes hEnc hOptEnc hSpecLen
  have hSrc : decoded.fields.source_port = clientPort := by
    have h := congrArg (fun x => x.srcPort.toNat) hHdr
    simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame,
      synSpec, loopbackSynSpec, loopbackSynOutgoing, TcpSegmentRfc.segOf, TcpSegmentRfc.hdr0] at h
    rw [UInt16.toNat_ofNat_of_lt' clientPort.hBounds,
      UInt16.toNat_ofNat_of_lt' decoded.fields.source_port.hBounds] at h
    exact UScalar.eq_of_val_eq h.symm
  have hDst : decoded.fields.destination_port = serverPort := by
    have h := congrArg (fun x => x.dstPort.toNat) hHdr
    simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame,
      synSpec, loopbackSynSpec, loopbackSynOutgoing, TcpSegmentRfc.segOf, TcpSegmentRfc.hdr0] at h
    rw [UInt16.toNat_ofNat_of_lt' serverPort.hBounds,
      UInt16.toNat_ofNat_of_lt' decoded.fields.destination_port.hBounds] at h
    exact UScalar.eq_of_val_eq h.symm
  have hSeq : decoded.fields.sequence = cliIss32 := by
    have h := congrArg (fun x => x.seq.toNat) hHdr
    simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame,
      synSpec, loopbackSynSpec, loopbackSynOutgoing, TcpSegmentRfc.segOf, TcpSegmentRfc.hdr0] at h
    rw [UInt32.toNat_ofNat_of_lt' cliIss32.hBounds,
      UInt32.toNat_ofNat_of_lt' decoded.fields.sequence.hBounds] at h
    exact UScalar.eq_of_val_eq h.symm
  have hAck : decoded.fields.acknowledgment = 0#u32 := by
    have h := congrArg (fun x => x.ack.toNat) hHdr
    simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame,
      synSpec, loopbackSynSpec, loopbackSynOutgoing, TcpSegmentRfc.segOf, TcpSegmentRfc.hdr0] at h
    rw [UInt32.toNat_ofNat_of_lt' (0#u32 : U32).hBounds,
      UInt32.toNat_ofNat_of_lt' decoded.fields.acknowledgment.hBounds] at h
    exact UScalar.eq_of_val_eq h.symm
  have hOff : decoded.fields.data_offset = 8#u8 := by
    have h := congrArg TcpProtoSpec.Header.dataOffset hHdr
    simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame, hOptArea] at h
    exact UScalar.eq_of_val_eq (by change decoded.fields.data_offset.val = 8; omega)
  have hFlags : decoded.fields.flags = arrive.SYN := by
    have h := congrArg TcpProtoSpec.Header.flags hHdr
    simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame,
      synSpec, loopbackSynSpec, loopbackSynOutgoing, TcpSegmentRfc.segOf, TcpSegmentRfc.hdr0] at h
    exact u8_eq_of_flags_ofNat_eq h.symm
  have hWin : decoded.fields.window = 8192#u16 := by
    have h := congrArg (fun x => x.window.toNat) hHdr
    simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame,
      synSpec, loopbackSynSpec, loopbackSynOutgoing, TcpSegmentRfc.segOf, TcpSegmentRfc.hdr0] at h
    rw [UInt16.toNat_ofNat_of_lt' (8192#u16 : U16).hBounds,
      UInt16.toNat_ofNat_of_lt' decoded.fields.window.hBounds] at h
    exact UScalar.eq_of_val_eq h.symm
  have hSum := TcpSegmentRfc.summary_of_rep decoded.options synSpec hRep
  have hMssVals : synSpec.mssValues = [1460] := by
    unfold TcpProtoSpec.Segment.mssValues; rw [hOptsEq]; decide
  have hWsVals : synSpec.wsValues = [0] := by
    unfold TcpProtoSpec.Segment.wsValues; rw [hOptsEq]; decide
  have hTsVals : synSpec.tsValues = [] := by
    unfold TcpProtoSpec.Segment.tsValues; rw [hOptsEq]; decide
  have hSackPerm : synSpec.hasSackPermitted = true := by
    unfold TcpProtoSpec.Segment.hasSackPermitted; rw [hOptsEq]; decide
  have hMss : decoded.options.mss = some 1460#u16 := by
    have hm := hSum.1
    rw [hMssVals] at hm
    cases hdm : decoded.options.mss with
    | none => simp [hdm] at hm
    | some v =>
      simp [hdm] at hm
      exact congrArg some (UScalar.eq_of_val_eq hm)
  have hWs : decoded.options.window_scale = some 0#u8 := by
    have hw := hSum.2.2.1
    rw [hWsVals] at hw
    cases hdw : decoded.options.window_scale with
    | none => simp [hdw] at hw
    | some v =>
      simp [hdw] at hw
      exact congrArg some (UScalar.eq_of_val_eq hw)
  have hTs : decoded.options.timestamps = none := by
    have ht := hSum.2.2.2.2.1
    rw [hTsVals] at ht
    cases hdt : decoded.options.timestamps with
    | none => rfl
    | some _ => simp [hdt] at ht
  have hSack : decoded.options.sack_permitted = .Yes := by
    have hs := hSum.2.2.2.2.2.2.1
    rw [hSackPerm] at hs
    cases hds : decoded.options.sack_permitted with
    | Yes => rfl
    | No => simp [hds] at hs
  have hSlLen : Slice.len synBytes = 32#usize :=
    UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact hLen32)
  have hSegOf : ∃ seg : arrive.Seg,
      arrive.seg_of decoded (Slice.len synBytes) = ok seg ∧
      seg.seq = cliIss32 ∧ seg.ack = 0#u32 ∧ seg.flags = arrive.SYN ∧
      seg.window = 8192#u16 ∧ seg.text = 0#usize ∧ seg.stamps = none := by
    unfold arrive.seg_of
    rw [hOff, hTs, hSlLen, hSeq, hAck, hFlags, hWin]
    have hCast8 : UScalar.cast .Usize (8#u8 : U8) = 8#usize :=
      UScalar.eq_of_val_eq (by
        rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by have := (8#usize : Usize).hBounds; simpa using this)]; rfl)
    have hMul32 : (4#usize * 8#usize : Result Usize) = ok 32#usize := by
      obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec
        (Usize.mul_spec (x := 4#usize) (y := 8#usize) (by
          have h32 := (32#usize : Usize).hBounds
          rw [Usize.max_def, Usize.numBits_def]
          change 4 * 8 ≤ 2 ^ UScalarTy.Usize.numBits - 1
          change 32 < 2 ^ UScalarTy.Usize.numBits at h32; omega))
      rwa [show v = 32#usize from UScalar.eq_of_val_eq (by simpa using hvv)] at hv
    have hSub0 : (32#usize - 32#usize : Result Usize) = ok 0#usize := by
      obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec
        (Usize.sub_spec (x := 32#usize) (y := 32#usize) (by change 32 ≤ 32; omega))
      rwa [show v = 0#usize from UScalar.eq_of_val_eq (by simpa using hvv)] at hv
    simp only [lift, Std.bind_ok, hCast8, hMul32, hSub0]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨seg, hSegOk, hSegSeq, hSegAck, hSegFlags, hSegWin, hSegText, hSegStamps⟩ := hSegOf
  obtain ⟨b13, hb13, hb13v⟩ := Library.ok_of_spec
    (Slice.index_usize_spec synBytes 13#usize (by
      have h13 : (13#usize : Usize).val = 13 := rfl; omega))
  have hB13Flags : b13 = arrive.SYN := by
    have hByte13 : TcpProtoSpec.byteAt (TcpSegmentRfc.tb synBytes.val) 13 = b13.val := by
      unfold TcpProtoSpec.byteAt
      rw [List.getD_eq_getElem?_getD]
      have h13 : synBytes.val[13]? = some b13 := by
        rw [List.getElem?_eq_getElem (by show 13 < synBytes.length; omega)]
        exact congrArg some hb13v.symm
      rw [TcpSegmentRfc.tb, List.getElem?_map, h13]; simp
    have hParseFlags : (TcpProtoSpec.parseHeader (TcpSegmentRfc.tb synBytes.val)).flags =
        TcpProtoSpec.Flags.ofNat b13.val := by
      unfold TcpProtoSpec.parseHeader
      simp [hByte13]
    have hHdrFlags : (TcpProtoSpec.parseHeader (TcpSegmentRfc.tb synBytes.val)).flags =
        TcpProtoSpec.Flags.ofNat arrive.SYN.val := by
      have hEncSpec := TcpProtoSpec.WireRoundTrip.decode_encode (TcpSegmentRfc.netOf net) synSpec hOptEnc hSpecLen
      rw [← hEnc] at hEncSpec
      obtain ⟨_, _, _, _, _, _, _, hSentEq⟩ := (TcpProtoSpec.Wire.decode_ok_iff _ _ _).1 hEncSpec
      have hPh := congrArg (fun s => s.header.flags) hSentEq
      simpa [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame,
        synSpec, loopbackSynSpec, loopbackSynOutgoing, TcpSegmentRfc.segOf, TcpSegmentRfc.hdr0] using hPh.symm
    exact u8_eq_of_flags_ofNat_eq (hParseFlags.symm.trans hHdrFlags)
  have hB13Syn : (b13 &&& arrive.SYN) ≠ 0#u8 := by
    rw [hB13Flags]; unfold arrive.SYN; decide
  exact ⟨decoded, seg, b13, hDec, hSrc, hDst, hSeq, hAck, hOff, hFlags, hWin,
    hMss, hWs, hTs, hSack, hSegOk, hSegSeq, hSegAck, hSegFlags, hSegWin, hSegText, hSegStamps,
    hb13, hB13Syn⟩

theorem loopback_congestion_opened_ok (mss iss : U64) (rep : congestion.Repair)
    (hMss : mss.val ≤ 2190) :
    ∃ cg : congestion.Congestion,
      congestion.Congestion.opened mss iss rep = ok cg ∧
      cg.recovery = .None := by
  unfold congestion.Congestion.opened congestion.Congestion.new
    congestion.initial_window congestion.LARGEST_WINDOW
  obtain ⟨lw, hLw, _⟩ := Library.ok_of_spec
    (U64.ShiftLeft_IScalar_spec (x := 65535#u64) (y := 14#i32) (by scalar_tac) (by scalar_tac))
  have hNotGt : ¬ (mss > 2190#u64) := by scalar_tac
  rw [ite_eq_right hNotGt]
  by_cases h1095 : mss > 1095#u64
  · rw [ite_eq_left h1095]
    obtain ⟨iw, hIw, _⟩ := Library.ok_of_spec (U64.mul_spec (x := 3#u64) (y := mss) (by scalar_tac))
    let cg : congestion.Congestion :=
      { cwnd := iw, ssthresh := lw, mss := mss, duplicate_acks := 0#u64, recovery := .None,
        round_end := 0#u64, recover := iss, repair := rep, hystart := .INITIAL }
    exact ⟨cg, by simp [hIw, hLw, cg], rfl⟩
  · rw [ite_eq_right h1095]
    obtain ⟨iw, hIw, _⟩ := Library.ok_of_spec (U64.mul_spec (x := 4#u64) (y := mss) (by scalar_tac))
    let cg : congestion.Congestion :=
      { cwnd := iw, ssthresh := lw, mss := mss, duplicate_acks := 0#u64, recovery := .None,
        round_end := 0#u64, recover := iss, repair := rep, hystart := .INITIAL }
    exact ⟨cg, by simp [hIw, hLw, cg], rfl⟩

theorem loopback_fixture_tcp_extra_with_keep_alive
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {stamp : time.Instant} {id : U32} {tcpKey udpKey : Array U8 32#usize}
    (f : BareIpLoopbackTcpPairFixture sources ports ipv4Ids stamp id tcpKey udpKey) :
    f.tcp1.owed = loopbackTcpOwed ∧
    f.closedRow.incarnation.send_cold.urgent_active = false ∧
    f.closedRow.incarnation.retrans.negative_advice_owed = false ∧
    f.closedRow.incarnation.last_keep_alive = seq.FAR := by
  obtain ⟨row, hNew⟩ := f.tcpNew
  rw [TcpEffect.Tcp.new_eq] at hNew
  obtain ⟨_, _, hNew⟩ := Library.bind_ok_inv hNew
  split at hNew
  · cases Result.ok_injective hNew
  obtain ⟨_, _, hNew⟩ := Library.bind_ok_inv hNew
  obtain ⟨_, _, hNew⟩ := Library.bind_ok_inv hNew
  split at hNew
  · cases Result.ok_injective hNew
  obtain ⟨_, _, hNew⟩ := Library.bind_ok_inv hNew
  change (if _ then ok none else _) = _ at hNew
  split at hNew
  · cases Result.ok_injective hNew
  obtain ⟨_, _, hNew⟩ := Library.bind_ok_inv hNew
  split at hNew
  swap
  · cases Result.ok_injective hNew
  obtain ⟨rows1, hRst, hNew⟩ := Library.bind_ok_inv hNew
  have hTcp0 : f.tcp0 = _ := (Option.some.inj (Result.ok_injective hNew)).symm
  have hMtu := f.tcpMtu
  unfold Tcp.set_device_mtu at hMtu
  have hTcp1 : f.tcp1 = { f.tcp0 with device_mtu := 1500#u32 } := (Result.ok_injective hMtu).symm
  have hOwedEq : f.tcp1.owed = loopbackTcpOwed := by rw [hTcp1, hTcp0]
  have hRows1 : rows1 = loopbackTwoTcpRows f.closedRow f.closedRow := by
    have h1 := f.tcpRowsEq
    rw [hTcp1, hTcp0] at h1
    exact h1
  unfold memory.reset_rows at hRst
  rw [loopback_row_count, Std.bind_ok, memory.reset_rows_loop] at hRst
  simp only [show (0#usize : Usize) < 2#usize by decide, ↓reduceIte, loopback_row_mut,
    Std.bind_ok, Std.uncurry_apply_pair] at hRst
  obtain ⟨rowsMid0, hStep0, hRst⟩ := Library.bind_ok_inv hRst
  obtain ⟨next0, hRst0, hMid0Eq⟩ := Library.bind_ok_inv hStep0
  have hRowsMid0 : rowsMid0 = loopbackTwoTcpRows next0 row := by
    have := (Result.ok_injective hMid0Eq).symm; exact this
  rw [hRowsMid0, StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl, Std.bind_ok, memory.reset_rows_loop] at hRst
  simp only [show (1#usize : Usize) < 2#usize by decide, ↓reduceIte, loopback_row_mut,
    Std.bind_ok, Std.uncurry_apply_pair] at hRst
  obtain ⟨rowsMid1, hStep1, hRst⟩ := Library.bind_ok_inv hRst
  obtain ⟨next1, _, hMid1Eq⟩ := Library.bind_ok_inv hStep1
  have hRowsMid1 : rowsMid1 = loopbackTwoTcpRows next0 next1 := by
    have := (Result.ok_injective hMid1Eq).symm; exact this
  rw [hRowsMid1, StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl, Std.bind_ok, memory.reset_rows_loop] at hRst
  simp only [show ¬ ((2#usize : Usize) < 2#usize) by decide, ↓reduceIte] at hRst
  have hRowsEq := (Result.ok_injective hRst).trans hRows1
  have hClosedEq : f.closedRow = next0 := by
    have := congrArg (fun v : alloc.vec.Vec LoopbackTcpRow => v.slice.val[0]?) hRowsEq
    exact (Option.some.inj this).symm
  rw [conn.Conn.reset_closed_in_place_eq] at hRst0
  obtain ⟨inc, hInc, hRst0⟩ := Library.bind_ok_inv hRst0
  obtain ⟨_, _, hRst0⟩ := Library.bind_ok_inv hRst0
  obtain ⟨_, _, hRst0⟩ := Library.bind_ok_inv hRst0
  obtain ⟨_, _, hRst0⟩ := Library.bind_ok_inv hRst0
  obtain ⟨_, _, hRst0⟩ := Library.bind_ok_inv hRst0
  obtain ⟨_, _, hRst0⟩ := Library.bind_ok_inv hRst0
  have hNext0Eq : next0 = _ := (Result.ok_injective hRst0).symm
  rw [conn.Incarnation.EMPTY_eq] at hInc
  obtain ⟨_, _, hInc⟩ := Library.bind_ok_inv hInc
  obtain ⟨_, _, hInc⟩ := Library.bind_ok_inv hInc
  have hIncEq : inc = _ := (Result.ok_injective hInc).symm
  refine ⟨hOwedEq, ?_, ?_, ?_⟩
  · rw [hClosedEq, hNext0Eq]; change inc.send_cold.urgent_active = false
    rw [hIncEq]; unfold conn.SendCold.EMPTY; rfl
  · rw [hClosedEq, hNext0Eq]; change inc.retrans.negative_advice_owed = false
    rw [hIncEq]; unfold conn.RetransLimits.DEFAULT; rfl
  · rw [hClosedEq, hNext0Eq]; change inc.last_keep_alive = seq.FAR
    rw [hIncEq]

theorem loopback_fixture_tcp_extra
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {stamp : time.Instant} {id : U32} {tcpKey udpKey : Array U8 32#usize}
    (f : BareIpLoopbackTcpPairFixture sources ports ipv4Ids stamp id tcpKey udpKey) :
    f.tcp1.owed = loopbackTcpOwed ∧
    f.closedRow.incarnation.send_cold.urgent_active = false ∧
    f.closedRow.incarnation.retrans.negative_advice_owed = false := by
  obtain ⟨hOwed, hUrgent, hAdvice, _⟩ := loopback_fixture_tcp_extra_with_keep_alive f
  exact ⟨hOwed, hUrgent, hAdvice⟩

theorem loopback_v4_pseudo_const :
    ∃ p : U64,
      fictionet_proto_tcp.segment.pseudo_const
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) = ok p ∧
      p.val < 2 ^ 34 := by
  unfold fictionet_proto_tcp.segment.pseudo_const fictionet_proto_tcp.segment.PROTOCOL
  have hA : (UScalar.cast .U64 bareIpLoopbackCidr.address).val = bareIpLoopbackCidr.address.val := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by have := bareIpLoopbackCidr.address.hBounds; scalar_tac)]
  have hP : (UScalar.cast .U64 (6#u8 : U8)).val = 6 := by
    rw [UScalar.cast_val_eq]; decide
  obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
    (U64.add_spec (x := UScalar.cast .U64 bareIpLoopbackCidr.address)
      (y := UScalar.cast .U64 bareIpLoopbackCidr.address)
      (by have := bareIpLoopbackCidr.address.hBounds; rw [hA]; scalar_tac))
  obtain ⟨i4, hi4, hi4v⟩ := Library.ok_of_spec
    (U64.add_spec (x := i2) (y := UScalar.cast .U64 (6#u8 : U8))
      (by have := bareIpLoopbackCidr.address.hBounds; rw [hA] at hi2v; rw [hP]; scalar_tac))
  refine ⟨i4, by simp only [lift, Std.bind_ok, hi2, hi4], ?_⟩
  have hB32 : (2 : Nat) ^ UScalarTy.U32.numBits = 4294967296 := by decide
  have := bareIpLoopbackCidr.address.hBounds
  rw [hB32] at this
  rw [hA] at hi2v; rw [hP] at hi4v; omega

#print axioms loopback_decode_encoded_tcp_segment
#print axioms loopback_syn_decode_and_seg
#print axioms loopback_congestion_opened_ok
#print axioms loopback_fixture_tcp_extra
#print axioms loopback_v4_pseudo_const

end StackGlue.Poll

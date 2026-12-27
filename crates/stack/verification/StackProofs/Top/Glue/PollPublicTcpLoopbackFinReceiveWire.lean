import StackProofs.Top.Glue.PollPublicTcpLoopbackFinWire
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeFinalAckWire

/-! # Native decode of the exact bare loopback FIN|ACK -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- Raw words and native decoded fields of the exact empty FIN|ACK emitted by the
client. The raw reads are the inputs of the native dispatcher. -/
structure LoopbackFinReceiveWireFields (bytes : Slice U8) (serverPort clientPort : U16)
    (clientSeq serverAck : U32) (advertised : U16) where
  dstSrcWord : U32
  src16Word : U32
  offsetFlagsWindowWord : U32
  offsetWord : U32
  high16Word : U32
  checksumWord : U32
  decoded : fictionet_proto_tcp.segment.Decoded
  seg : arrive.Seg
  size : bytes.length = 20
  ports : be32 bytes 0#usize = ok dstSrcWord
  sourceShift : dstSrcWord >>> 16#i32 = ok src16Word
  source : UScalar.cast .U16 src16Word = clientPort
  destination : UScalar.cast .U16 (dstSrcWord &&& 65535#u32) = serverPort
  sequence : be32 bytes 4#usize = ok clientSeq
  acknowledgment : be32 bytes 8#usize = ok serverAck
  flagsWindow : be32 bytes 12#usize = ok offsetFlagsWindowWord
  offsetShift : offsetFlagsWindowWord >>> 28#i32 = ok offsetWord
  flagsShift : offsetFlagsWindowWord >>> 16#i32 = ok high16Word
  offset : UScalar.cast .Usize offsetWord = 5#usize
  flags : UScalar.cast .U8 (high16Word &&& 255#u32) = arrive.ACK ||| arrive.FIN
  window : UScalar.cast .U16 (offsetFlagsWindowWord &&& 65535#u32) = advertised
  sum : be32 bytes 16#usize = ok checksumWord
  byteFlags : Slice.index_usize bytes 13#usize = ok (arrive.ACK ||| arrive.FIN)
  decode : fictionet_proto_tcp.segment.decode_received loopbackFinalAckNet bytes = ok (.Ok decoded)
  segment : arrive.seg_of decoded (Slice.len bytes) = ok seg
  decodedSource : decoded.fields.source_port = clientPort
  decodedDestination : decoded.fields.destination_port = serverPort
  decodedStamps : decoded.options.timestamps = none
  decodedSack : decoded.options.sack_len = 0#u8
  segEmpty : seg.text = 0#usize
  segFlags : seg.flags = arrive.ACK ||| arrive.FIN
  segSequence : seg.seq = clientSeq
  segAck : seg.ack = serverAck
  segWindow : seg.window = advertised
  segStamps : seg.stamps = none
  checksum : TcpProtoSpec.checksumOk (TcpSegmentRfc.netOf loopbackFinalAckNet)
    (TcpSegmentRfc.tb bytes.val) = true

theorem loopback_native_fin_receive_wire_window (row : LoopbackTcpRow) (clientSeq serverAck : U32)
    (advertised : U16) (bytes : Slice U8) (size : bytes.length = 20)
    (encoded : TcpSegmentRfc.tb bytes.val =
      TcpProtoSpec.WireRoundTrip.encode (TcpSegmentRfc.netOf loopbackFinalAckNet)
        (TcpSegmentRfc.segOf (loopbackFinOutgoingWindow row clientSeq serverAck advertised) [] [])) :
    Nonempty (LoopbackFinReceiveWireFields bytes row.incarnation.ends.remote_port
      row.incarnation.ends.local_port clientSeq serverAck advertised) := by
  let serverPort := row.incarnation.ends.remote_port
  let clientPort := row.incarnation.ends.local_port
  let spec := TcpSegmentRfc.segOf (loopbackFinOutgoingWindow row clientSeq serverAck advertised) [] []
  have opts : spec.options = [] := rfl
  have encodable : TcpProtoSpec.WireRoundTrip.OptionsEncodable spec.options := by
    rw [opts]
    refine ⟨?_, by decide⟩
    intro option present
    cases present
  have optionLen : (TcpProtoSpec.WireRoundTrip.optionAreaOf spec.options).length = 0 := by
    rw [opts]; decide
  have sizeFits : 20 + (TcpProtoSpec.WireRoundTrip.optionAreaOf spec.options).length +
      spec.data.length ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf loopbackFinalAckNet) := by
    have dataLen : spec.data.length = 0 := rfl
    rw [optionLen, dataLen]; decide
  obtain ⟨d, decode, header, rep⟩ := loopback_decode_encoded_tcp_segment loopbackFinalAckNet spec
    bytes encoded encodable sizeFits
  have specDecode := TcpProtoSpec.WireRoundTrip.decode_encode
    (TcpSegmentRfc.netOf loopbackFinalAckNet) spec encodable sizeFits
  rw [← encoded] at specDecode
  obtain ⟨_, _, _, _, checksum, _, _, parsed⟩ := (TcpProtoSpec.Wire.decode_ok_iff _ _ _).mp specDecode
  have headerEq : TcpSegmentRfc.hdrOf d.fields = TcpProtoSpec.parseHeader (TcpSegmentRfc.tb bytes.val) := by
    exact header.symm.trans (congrArg TcpProtoSpec.Segment.header parsed)
  have source : d.fields.source_port = clientPort := by
    have eq := congrArg (fun h => h.srcPort.toNat) header
    simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame,
      spec, loopbackFinOutgoingWindow, TcpSegmentRfc.segOf, TcpSegmentRfc.hdr0] at eq
    rw [UInt16.toNat_ofNat_of_lt' clientPort.hBounds,
      UInt16.toNat_ofNat_of_lt' d.fields.source_port.hBounds] at eq
    exact UScalar.eq_of_val_eq eq.symm
  have destination : d.fields.destination_port = serverPort := by
    have eq := congrArg (fun h => h.dstPort.toNat) header
    simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame,
      spec, loopbackFinOutgoingWindow, TcpSegmentRfc.segOf, TcpSegmentRfc.hdr0] at eq
    rw [UInt16.toNat_ofNat_of_lt' serverPort.hBounds,
      UInt16.toNat_ofNat_of_lt' d.fields.destination_port.hBounds] at eq
    exact UScalar.eq_of_val_eq eq.symm
  have sequence : d.fields.sequence = clientSeq := by
    have eq := congrArg (fun h => h.seq.toNat) header
    simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame,
      spec, loopbackFinOutgoingWindow, TcpSegmentRfc.segOf, TcpSegmentRfc.hdr0] at eq
    rw [UInt32.toNat_ofNat_of_lt' clientSeq.hBounds,
      UInt32.toNat_ofNat_of_lt' d.fields.sequence.hBounds] at eq
    exact UScalar.eq_of_val_eq eq.symm
  have acknowledgment : d.fields.acknowledgment = serverAck := by
    have eq := congrArg (fun h => h.ack.toNat) header
    simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame,
      spec, loopbackFinOutgoingWindow, TcpSegmentRfc.segOf, TcpSegmentRfc.hdr0] at eq
    rw [UInt32.toNat_ofNat_of_lt' serverAck.hBounds,
      UInt32.toNat_ofNat_of_lt' d.fields.acknowledgment.hBounds] at eq
    exact UScalar.eq_of_val_eq eq.symm
  have flags : d.fields.flags = arrive.ACK ||| arrive.FIN := by
    have eq := congrArg TcpProtoSpec.Header.flags header
    simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame,
      spec, loopbackFinOutgoingWindow, TcpSegmentRfc.segOf, TcpSegmentRfc.hdr0] at eq
    exact loopback_u8_eq_of_flags_ofNat_eq eq.symm
  have windowEq : d.fields.window = advertised := by
    have eq := congrArg (fun h => h.window.toNat) header
    simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame,
      spec, loopbackFinOutgoingWindow, TcpSegmentRfc.segOf, TcpSegmentRfc.hdr0] at eq
    rw [UInt16.toNat_ofNat_of_lt' advertised.hBounds,
      UInt16.toNat_ofNat_of_lt' d.fields.window.hBounds] at eq
    exact UScalar.eq_of_val_eq eq.symm
  have offset : d.fields.data_offset.val = 5 := by
    have eq := congrArg TcpProtoSpec.Header.dataOffset header
    simpa [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame, optionLen] using eq.symm
  obtain ⟨timestamps, noSack⟩ := TcpLayerTopDataTakePredictedDecode.rep_nil d.options (opts ▸ rep)
  obtain ⟨w0, i1, _, w3, i3, i4, _, sq, ak, w4, len, hw0, hi1, hSrc, hDst, hSq, hAk, hw3, hi3, hi4,
    hFlags, hw4, hLen, _, _⟩ := TcpLayerTopCloseArriveUntaken.be32_hdr_ports_flags bytes
      (by omega) d headerEq
  have headFits : 4 * d.fields.data_offset.val ≤ bytes.length := by simp [offset, size]
  obtain ⟨seg, segRun, segSq, segAck, segFlags, segWin, _, segLen, segText, segTs⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec d bytes headFits
  obtain ⟨_, _, raw, _, rawRun, _, rawEq⟩ :=
    TcpLayerTopDataTakePredictedDecode.predicted_seg loopbackFinalAckNet bytes d decode
      w0 sq ak w3 i1 i3 i4 len hw0 hSq hAk hw3 hi1 hi3 hi4 hLen
  rw [segRun] at rawRun
  obtain rfl := Result.ok_injective rawRun
  have eqSq : sq = clientSeq := (congrArg arrive.Seg.seq rawEq).symm.trans (segSq.trans sequence)
  have eqAck : ak = serverAck :=
    (congrArg arrive.Seg.ack rawEq).symm.trans (segAck.trans acknowledgment)
  have eqWin : UScalar.cast .U16 (w3 &&& 65535#u32) = advertised :=
    (congrArg arrive.Seg.window rawEq).symm.trans (segWin.trans windowEq)
  have len20 : len.val = 20 := by
    rw [← congrArg (fun x : arrive.Seg => x.at.val) rawEq, segLen, offset]
  have offset5 : UScalar.cast .Usize i3 = 5#usize := by
    have hv := TcpLayerArrive.mul_ok _ _ _ hLen
    rw [len20] at hv
    apply UScalar.eq_of_val_eq
    change (UScalar.cast .Usize i3).val = 5
    have four : (4#usize : Usize).val = 4 := rfl
    rw [four] at hv
    omega
  obtain ⟨b13, hb13, hVal13⟩ := Library.ok_of_spec
    (Slice.index_usize_spec bytes 13#usize (by simpa using (show 13 < bytes.length by omega)))
  have byte13 : TcpProtoSpec.byteAt (TcpSegmentRfc.tb bytes.val) 13 = b13.val := by
    unfold TcpProtoSpec.byteAt
    rw [List.getD_eq_getElem?_getD, TcpSegmentRfc.tb, List.getElem?_map]
    have h13 : bytes.val[13]? = some b13 := by
      rw [List.getElem?_eq_getElem (by show 13 < bytes.length; omega)]
      exact congrArg some hVal13.symm
    simp [h13]
  have flag13 : b13 = arrive.ACK ||| arrive.FIN := by
    apply loopback_u8_eq_of_flags_ofNat_eq
    have hf := congrArg TcpProtoSpec.Header.flags headerEq
    have parsedFlags : (TcpProtoSpec.parseHeader (TcpSegmentRfc.tb bytes.val)).flags =
        TcpProtoSpec.Flags.ofNat b13.val := by unfold TcpProtoSpec.parseHeader; simp [byte13]
    rw [parsedFlags] at hf
    simpa [TcpSegmentRfc.hdrOf, flags] using hf.symm
  have empty : seg.text = 0#usize := by
    apply UScalar.eq_of_val_eq
    rw [segText, size, offset]
    rfl
  exact ⟨⟨w0, i1, w3, i3, i4, w4, d, seg, size, hw0, hi1, hSrc.trans source, hDst.trans destination,
    eqSq ▸ hSq, eqAck ▸ hAk, hw3, hi3, hi4, offset5, hFlags.trans flags, eqWin, hw4, flag13 ▸ hb13,
    decode, segRun, source, destination, timestamps, noSack, empty, segFlags.trans flags,
    segSq.trans sequence, segAck.trans acknowledgment, segWin.trans windowEq,
    by rw [segTs, timestamps], checksum⟩⟩

theorem loopback_native_fin_receive_wire (row : LoopbackTcpRow) (clientSeq serverAck : U32)
    (bytes : Slice U8) (size : bytes.length = 20)
    (encoded : TcpSegmentRfc.tb bytes.val =
      TcpProtoSpec.WireRoundTrip.encode (TcpSegmentRfc.netOf loopbackFinalAckNet)
        (TcpSegmentRfc.segOf (loopbackFinOutgoing row clientSeq serverAck) [] [])) :
    Nonempty (LoopbackFinReceiveWireFields bytes row.incarnation.ends.remote_port
      row.incarnation.ends.local_port clientSeq serverAck 8186#u16) :=
  loopback_native_fin_receive_wire_window row clientSeq serverAck 8186#u16 bytes size encoded

#print axioms loopback_native_fin_receive_wire_window
#print axioms loopback_native_fin_receive_wire

end StackGlue.Poll

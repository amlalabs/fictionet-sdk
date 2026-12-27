import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoDataWrite
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeSynAckDecode
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Data.Take.Predicted.Decode
import StackProofs.Top.Glue.PollPublicTcpLoopbackSendOpen

/-! # Wire fields of the six-byte loopback echo data segment

The raw header words the native TCP prediction path reads from the exact
26-octet PSH|ACK segment `TcpProtoSpec.WireRoundTrip.encode` gives for
`loopbackEchoDataOutgoing` with the six echo octets, and the window-line
choice `arrive.Conn.record_window` makes on a receiving row. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_tcp

set_option autoImplicit false

namespace StackGlue.Poll

/-- The six-byte echo data segment sent from `localPort` to `remotePort` at
wire sequence `pos`, acknowledging `ack` and advertising `window`. -/
def loopbackEchoDataSpecWindow (localPort remotePort : U16) (pos ack : U32) (window : U16) :
    TcpProtoSpec.Segment :=
  TcpSegmentRfc.segOf (loopbackEchoDataOutgoingWindow localPort remotePort pos ack window) []
    loopbackEchoPayload.val

/-- The six-byte echo data segment the peer sends from `localPort` to
`remotePort` at wire sequence `pos`, acknowledging `ack`. -/
def loopbackEchoDataSpec (localPort remotePort : U16) (pos ack : U32) : TcpProtoSpec.Segment :=
  TcpSegmentRfc.segOf (loopbackEchoDataOutgoing localPort remotePort pos ack) [] loopbackEchoPayload.val

/-- Raw words and native decoded fields of the exact six-byte PSH|ACK data
segment advertising `window`. The raw reads are the inputs of the TCP
prediction path. -/
structure LoopbackEchoDataWireFieldsAt (bytes : Slice U8) (srcPort dstPort : U16)
    (seqWire ackWire : U32) (window : U16) where
  dstSrcWord : U32
  src16Word : U32
  offsetFlagsWindowWord : U32
  offsetWord : U32
  high16Word : U32
  checksumWord : U32
  size : bytes.length = 26
  ports : be32 bytes 0#usize = ok dstSrcWord
  sourceShift : dstSrcWord >>> 16#i32 = ok src16Word
  source : UScalar.cast .U16 src16Word = srcPort
  destination : UScalar.cast .U16 (dstSrcWord &&& 65535#u32) = dstPort
  sequence : be32 bytes 4#usize = ok seqWire
  acknowledgment : be32 bytes 8#usize = ok ackWire
  flagsWindow : be32 bytes 12#usize = ok offsetFlagsWindowWord
  offsetShift : offsetFlagsWindowWord >>> 28#i32 = ok offsetWord
  flagsShift : offsetFlagsWindowWord >>> 16#i32 = ok high16Word
  offset : UScalar.cast .Usize offsetWord = 5#usize
  flags : UScalar.cast .U8 (high16Word &&& 255#u32) = arrive.ACK ||| arrive.PSH
  window : UScalar.cast .U16 (offsetFlagsWindowWord &&& 65535#u32) = window
  sum : be32 bytes 16#usize = ok checksumWord
  byteFlags : Slice.index_usize bytes 13#usize = ok (arrive.ACK ||| arrive.PSH)
  payload : bytes.val.drop 20 = loopbackEchoPayload.val
  checksum : TcpProtoSpec.checksumOk
    (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
    (TcpSegmentRfc.tb bytes.val) = true

/-- The wire fields of the first data segment, which advertises 8192. -/
abbrev LoopbackEchoDataWireFields (bytes : Slice U8) (srcPort dstPort : U16)
    (seqWire ackWire : U32) :=
  LoopbackEchoDataWireFieldsAt bytes srcPort dstPort seqWire ackWire 8192#u16

/-- The exact encoding of the six-byte echo data segment advertising `window`
has these wire fields. -/
theorem loopback_echo_data_wire_fields_at (srcPort dstPort : U16) (pos ack : U32) (window : U16)
    (bytes : Slice U8)
    (encoded : TcpSegmentRfc.tb bytes.val =
      TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (loopbackEchoDataSpecWindow srcPort dstPort pos ack window)) :
    Nonempty (LoopbackEchoDataWireFieldsAt bytes srcPort dstPort pos ack window) := by
  let net : fictionet_proto_tcp.segment.Network :=
    .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address
  let spec := loopbackEchoDataSpecWindow srcPort dstPort pos ack window
  have opts : spec.options = [] := rfl
  have dataEq : spec.data = TcpSegmentRfc.tb loopbackEchoPayload.val := rfl
  have encodable : TcpProtoSpec.WireRoundTrip.OptionsEncodable spec.options := by
    rw [opts]
    refine ⟨?_, by decide⟩
    intro option present
    cases present
  have optionLen : (TcpProtoSpec.WireRoundTrip.optionAreaOf spec.options).length = 0 := by
    rw [opts]; decide
  have dataLen : spec.data.length = 6 := by
    rw [dataEq, TcpSegmentRfc.tb_length]; exact loopbackEchoPayload_len
  have sizeFits : 20 + (TcpProtoSpec.WireRoundTrip.optionAreaOf spec.options).length +
      spec.data.length ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) := by
    rw [optionLen, dataLen]; decide
  have size : bytes.length = 26 := by
    have e := congrArg List.length encoded
    rw [TcpSegmentRfc.tb_length, TcpProtoSpec.WireRoundTrip.encode_length, optionLen, dataLen] at e
    exact e
  have payload : bytes.val.drop 20 = loopbackEchoPayload.val := by
    have e := congrArg (List.drop 20) encoded
    have area : TcpProtoSpec.WireRoundTrip.optionAreaOf spec.options = [] :=
      List.eq_nil_of_length_eq_zero optionLen
    have area' : TcpProtoSpec.WireRoundTrip.optionAreaOf
        (loopbackEchoDataSpecWindow srcPort dstPort pos ack window).options = [] := area
    simp only [TcpProtoSpec.WireRoundTrip.encode, List.append_assoc] at e
    rw [List.drop_left' (TcpProtoSpec.WireRoundTrip.headerBytes_length _), area',
      List.nil_append] at e
    change List.drop 20 (TcpSegmentRfc.tb bytes.val) = TcpSegmentRfc.tb loopbackEchoPayload.val at e
    rw [TcpSegmentRfc.tb, ← List.map_drop] at e
    apply List.ext_getElem
    · have e' := congrArg List.length e
      simpa using e'
    · intro i h1 h2
      have e' := congrArg (fun l => l[i]?) e
      simp only [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
        TcpSegmentRfc.tb, Option.map_some, Option.some.injEq] at e'
      apply UScalar.eq_of_val_eq
      have := congrArg UInt8.toNat e'
      simpa using this
  obtain ⟨d, decode, header, rep⟩ := loopback_decode_encoded_tcp_segment net spec
    bytes encoded encodable sizeFits
  have specDecode := TcpProtoSpec.WireRoundTrip.decode_encode
    (TcpSegmentRfc.netOf net) spec encodable sizeFits
  rw [← encoded] at specDecode
  obtain ⟨_, _, _, _, checksum, _, _, parsed⟩ := (TcpProtoSpec.Wire.decode_ok_iff _ _ _).mp specDecode
  have headerEq : TcpSegmentRfc.hdrOf d.fields = TcpProtoSpec.parseHeader (TcpSegmentRfc.tb bytes.val) := by
    exact header.symm.trans (congrArg TcpProtoSpec.Segment.header parsed)
  have source : d.fields.source_port = srcPort := by
    have eq := congrArg (fun h => h.srcPort.toNat) header
    simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame,
      spec, loopbackEchoDataSpecWindow, loopbackEchoDataOutgoingWindow, TcpSegmentRfc.segOf, TcpSegmentRfc.hdr0] at eq
    rw [UInt16.toNat_ofNat_of_lt' srcPort.hBounds,
      UInt16.toNat_ofNat_of_lt' d.fields.source_port.hBounds] at eq
    exact UScalar.eq_of_val_eq eq.symm
  have destination : d.fields.destination_port = dstPort := by
    have eq := congrArg (fun h => h.dstPort.toNat) header
    simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame,
      spec, loopbackEchoDataSpecWindow, loopbackEchoDataOutgoingWindow, TcpSegmentRfc.segOf, TcpSegmentRfc.hdr0] at eq
    rw [UInt16.toNat_ofNat_of_lt' dstPort.hBounds,
      UInt16.toNat_ofNat_of_lt' d.fields.destination_port.hBounds] at eq
    exact UScalar.eq_of_val_eq eq.symm
  have sequence : d.fields.sequence = pos := by
    have eq := congrArg (fun h => h.seq.toNat) header
    simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame,
      spec, loopbackEchoDataSpecWindow, loopbackEchoDataOutgoingWindow, TcpSegmentRfc.segOf, TcpSegmentRfc.hdr0] at eq
    rw [UInt32.toNat_ofNat_of_lt' pos.hBounds,
      UInt32.toNat_ofNat_of_lt' d.fields.sequence.hBounds] at eq
    exact UScalar.eq_of_val_eq eq.symm
  have acknowledgment : d.fields.acknowledgment = ack := by
    have eq := congrArg (fun h => h.ack.toNat) header
    simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame,
      spec, loopbackEchoDataSpecWindow, loopbackEchoDataOutgoingWindow, TcpSegmentRfc.segOf, TcpSegmentRfc.hdr0] at eq
    rw [UInt32.toNat_ofNat_of_lt' ack.hBounds,
      UInt32.toNat_ofNat_of_lt' d.fields.acknowledgment.hBounds] at eq
    exact UScalar.eq_of_val_eq eq.symm
  have flags : d.fields.flags = arrive.ACK ||| arrive.PSH := by
    have eq := congrArg TcpProtoSpec.Header.flags header
    simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame,
      spec, loopbackEchoDataSpecWindow, loopbackEchoDataOutgoingWindow, TcpSegmentRfc.segOf, TcpSegmentRfc.hdr0] at eq
    exact loopback_u8_eq_of_flags_ofNat_eq eq.symm
  have windowEq : d.fields.window = window := by
    have eq := congrArg (fun h => h.window.toNat) header
    simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame,
      spec, loopbackEchoDataSpecWindow, loopbackEchoDataOutgoingWindow, TcpSegmentRfc.segOf, TcpSegmentRfc.hdr0] at eq
    rw [UInt16.toNat_ofNat_of_lt' window.hBounds,
      UInt16.toNat_ofNat_of_lt' d.fields.window.hBounds] at eq
    exact UScalar.eq_of_val_eq eq.symm
  have offset : d.fields.data_offset.val = 5 := by
    have eq := congrArg TcpProtoSpec.Header.dataOffset header
    simpa [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame, optionLen] using eq.symm
  obtain ⟨w0, i1, _, w3, i3, i4, _, sq, ak, w4, len, hw0, hi1, hSrc, hDst, hSq, hAk, hw3, hi3, hi4,
    hFlags, hw4, hLen, _, _⟩ := TcpLayerTopCloseArriveUntaken.be32_hdr_ports_flags bytes
      (by omega) d headerEq
  have headFits : 4 * d.fields.data_offset.val ≤ bytes.length := by simp [offset, size]
  obtain ⟨seg, segRun, segSq, segAck, _, segWin, _, segLen, _, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec d bytes headFits
  obtain ⟨_, _, raw, _, rawRun, _, rawEq⟩ :=
    TcpLayerTopDataTakePredictedDecode.predicted_seg net bytes d decode
      w0 sq ak w3 i1 i3 i4 len hw0 hSq hAk hw3 hi1 hi3 hi4 hLen
  rw [segRun] at rawRun
  obtain rfl := Result.ok_injective rawRun
  have eqSq : sq = pos := (congrArg arrive.Seg.seq rawEq).symm.trans (segSq.trans sequence)
  have eqAck : ak = ack :=
    (congrArg arrive.Seg.ack rawEq).symm.trans (segAck.trans acknowledgment)
  have eqWin : UScalar.cast .U16 (w3 &&& 65535#u32) = window :=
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
  have flag13 : b13 = arrive.ACK ||| arrive.PSH := by
    apply loopback_u8_eq_of_flags_ofNat_eq
    have hf := congrArg TcpProtoSpec.Header.flags headerEq
    have parsedFlags : (TcpProtoSpec.parseHeader (TcpSegmentRfc.tb bytes.val)).flags =
        TcpProtoSpec.Flags.ofNat b13.val := by unfold TcpProtoSpec.parseHeader; simp [byte13]
    rw [parsedFlags] at hf
    simpa [TcpSegmentRfc.hdrOf, flags] using hf.symm
  exact ⟨⟨w0, i1, w3, i3, i4, w4, size, hw0, hi1, hSrc.trans source, hDst.trans destination,
    eqSq ▸ hSq, eqAck ▸ hAk, hw3, hi3, hi4, offset5, hFlags.trans flags,
    eqWin, hw4, flag13 ▸ hb13, payload, checksum⟩⟩

/-- The exact encoding of the first six-byte echo data segment has these wire
fields. -/
theorem loopback_echo_data_wire_fields (srcPort dstPort : U16) (pos ack : U32) (bytes : Slice U8)
    (encoded : TcpSegmentRfc.tb bytes.val =
      TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (loopbackEchoDataSpec srcPort dstPort pos ack)) :
    Nonempty (LoopbackEchoDataWireFields bytes srcPort dstPort pos ack) :=
  loopback_echo_data_wire_fields_at srcPort dstPort pos ack 8192#u16 bytes encoded

/-- The window line `arrive.Conn.record_window` keeps or moves on a row
taking an acceptable segment at `position` acknowledging `ack` (RFC 9293
section 3.10.7.4, fifth check: SND.WL1/SND.WL2). -/
def loopbackEchoWindowLine (wl1 wl2 position ack : U64) : Result (U64 × U64) := do
  let i ← seq.wire position
  let i1 ← seq.wire wl1
  let d ← lift (core.num.U32.wrapping_sub i i1)
  let newer ←
    if d = 0#u32 then do
      let i2 ← seq.wire wl2
      let i3 ← seq.wire ack
      seq.le32 i2 i3
    else seq.le32 0#u32 d
  ok (if newer then (position, ack) else (wl1, wl2))

/-- The reached fields of an established loopback row that the native
header-predicted data path (crates/layers/tcp/src/lib.rs `take_predicted`) reads when
the segment advertises `window` and the row's own window has `room` octets left, including its native guards
`last_keep_alive == FAR`, `(recv.next >> 61) == 0` and `window > 0`, and only a
not-yet-due wake timer. It says nothing about the cold mask or the send ring,
so the actual established rows fit. -/
structure LoopbackEchoReceiveRowFieldsAt (row : LoopbackTcpRow)
    (localPort remotePort : U16) (sendSeq recvNext : U64) (window : U16) (room : Nat := 8192) : Prop where
  state : row.incarnation.state = .Established
  now : row.now = 0#u64
  ends : row.incarnation.ends =
    { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address,
      local_port := localPort, remote_port := remotePort }
  idle : row.incarnation.idle = .Off
  sendUna : row.incarnation.send.una = sendSeq
  sendMax : row.incarnation.send.max = sendSeq
  sendWindow : row.incarnation.send.window.val = window.val ∧ LoopbackSendOpen row.incarnation.send
  sendFin : row.incarnation.send.fin = .None
  sendBufLen : row.send_buffer.len = 0#usize
  recvNextEq : row.incarnation.recv.next = recvNext
  recvEdge : row.incarnation.recv.edge.val = recvNext.val + room
  sendShift : row.incarnation.agreed.send_shift = 0#u8
  stampsOff : row.incarnation.agreed.stamps = .Off
  ackDelayZero : row.settings.ack_delay_ms = 0#u64
  txBaseSum : ∃ pc, fictionet_proto_tcp.segment.pseudo_const row.incarnation.ends.network = ok pc ∧
    row.incarnation.tx_base_sum.val = pc.val + localPort.val + remotePort.val
  txMaxLen : fictionet_proto_tcp.segment.max_segment_len row.incarnation.ends.network =
    ok row.incarnation.tx_max_len
  recvBufStart : row.recv_buffer.start = 0#usize
  recvBufLen : row.recv_buffer.len = 0#usize
  recvBufCap : row.recv_buffer.storage.val.length = 8192
  earlyLen : row.early.len = 0#usize
  wakeLater : row.incarnation.timers.wake > 0#u64
  keepAliveFar : row.incarnation.last_keep_alive = seq.FAR
  recvBelowShift : recvNext.val < 2 ^ 61
  windowPos : 0 < window.val

/-- The receive fields for the first data segment, which advertises 8192. -/
abbrev LoopbackEchoReceiveRowFields (row : LoopbackTcpRow) (localPort remotePort : U16)
    (sendSeq recvNext : U64) :=
  LoopbackEchoReceiveRowFieldsAt row localPort remotePort sendSeq recvNext 8192#u16

/-- The anchor's established row fields, with the two native guards the anchor
does not record, give the receive fields. -/
theorem LoopbackEchoReceiveRowFields.of_established {row : LoopbackTcpRow}
    {localPort remotePort : U16} {sendSeq recvNext : U64}
    (est : LoopbackTcpEstablishedRowFields row localPort remotePort sendSeq recvNext)
    (keepAlive : row.incarnation.last_keep_alive = seq.FAR)
    (recvLow : recvNext.val < 2 ^ 61) :
    LoopbackEchoReceiveRowFields row localPort remotePort sendSeq recvNext where
  state := est.state
  now := est.now
  ends := est.ends
  idle := est.idle
  sendUna := est.sendUna
  sendMax := est.sendMax
  sendWindow := ⟨by rw [est.sendWindow.1]; rfl, est.sendWindow.2⟩
  sendFin := est.sendFin
  sendBufLen := est.sendBufLen
  recvNextEq := est.recvNextEq
  recvEdge := est.recvEdge
  sendShift := est.sendShift
  stampsOff := est.stampsOff
  ackDelayZero := est.ackDelayZero
  txBaseSum := est.txBaseSum
  txMaxLen := est.txMaxLen
  recvBufStart := est.recvBufStart
  recvBufLen := est.recvBufLen
  recvBufCap := est.recvBufCap
  earlyLen := est.earlyLen
  wakeLater := by rw [est.timersIdle.2.2.2.2.2]; unfold seq.FAR; decide
  keepAliveFar := keepAlive
  recvBelowShift := recvLow
  windowPos := by decide

#print axioms loopback_echo_data_wire_fields_at
#print axioms loopback_echo_data_wire_fields
#print axioms LoopbackEchoReceiveRowFields.of_established

end StackGlue.Poll

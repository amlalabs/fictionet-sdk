import StackProofs.Top.Glue.PollPublicTcpLoopbackFinPlan
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangePureAck

/-! # Native FIN|ACK header write and exact wire readback -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

def loopbackFinPlan (row : LoopbackTcpRow) : output.Plan :=
  { seq := row.incarnation.send.next, text := 0#u64, flags := arrive.ACK ||| arrive.FIN }

private theorem fin_cast_text (row : LoopbackTcpRow) :
    UScalar.cast .Usize (loopbackFinPlan row).text = 0#usize :=
  UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; change 0 % _ = 0; simp)

def loopbackFinOutgoingWindow (row : LoopbackTcpRow) (sequence acknowledgment : U32) (window : U16) :
    fictionet_proto_tcp.segment.Outgoing :=
  { source_port := row.incarnation.ends.local_port
    destination_port := row.incarnation.ends.remote_port
    sequence, acknowledgment
    flags := arrive.ACK ||| arrive.FIN
    window
    urgent := 0#u16
    options := TcpLayerSegmentOut.estSummary none }

def loopbackFinOutgoing (row : LoopbackTcpRow) (sequence acknowledgment : U32) :
    fictionet_proto_tcp.segment.Outgoing :=
  loopbackFinOutgoingWindow row sequence acknowledgment 8186#u16

/-- The native writer emits a checksummed twenty-byte FIN|ACK at SND.NXT,
with the current receive acknowledgment, retained receive window, and no
payload. -/
theorem loopback_native_fin_write_window
    (row : LoopbackTcpRow) (out : Slice U8)
    (window : U16)
    (windowField : output.Conn.window_field bRef bMut eRef eMut row (arrive.ACK ||| arrive.FIN) = ok window)
    (coldClear : (row.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8)
    (stamps : row.incarnation.agreed.stamps = .Off)
    (network : row.incarnation.ends.network = .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
    (checksum : TcpLayerTopInv.TxChecksumAndMtuOk row)
    (outLength : out.length = 20) :
    ∃ (built : output.Built) (written : Slice U8) (seg : TcpProtoSpec.Segment),
      built.plan = loopbackFinPlan row ∧ built.header = 20#usize ∧
      output.Conn.build bRef bMut eRef eMut row (loopbackFinPlan row) = ok (some built) ∧
      output.Conn.write bRef bMut eRef eMut row built out = ok (true, written) ∧
      written.length = 20 ∧
      TcpProtoSpec.decode (TcpSegmentRfc.netOf row.incarnation.ends.network)
        (TcpSegmentRfc.tb written.val) = .ok seg ∧
      seg.header.seq = UInt32.ofNat row.incarnation.send.next.val ∧
      seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val ∧
      seg.header.flags.ack = true ∧ seg.header.flags.syn = false ∧
      seg.header.flags.fin = true ∧ seg.data = [] ∧
      ∃ sequence acknowledgment,
        seq.wire row.incarnation.send.next = ok sequence ∧ seq.wire row.incarnation.recv.next = ok acknowledgment ∧
        TcpSegmentRfc.tb written.val = TcpProtoSpec.WireRoundTrip.encode
          (TcpSegmentRfc.netOf row.incarnation.ends.network)
          (TcpSegmentRfc.segOf (loopbackFinOutgoingWindow row sequence acknowledgment window) [] []) := by
  let plan := loopbackFinPlan row
  let built : output.Built := { plan, header := 20#usize, window }
  have ordinary : output.Conn.needs_full_header bRef bMut eRef eMut row plan = ok false := by
    have noSyn : plan.flags &&& arrive.SYN = 0#u8 := by
      change (arrive.ACK ||| arrive.FIN) &&& arrive.SYN = 0#u8
      rw [arrive.ACK_eq, arrive.FIN_eq, arrive.SYN_eq]
      decide
    simp [TcpEffect.needs_full_header_val, coldClear, noSyn]
  have build : output.Conn.build bRef bMut eRef eMut row plan = ok (some built) :=
    loopback_native_fin_build_window row window windowField stamps coldClear
  obtain ⟨⟨pc, pseudo, sumEq⟩, maxEq⟩ := checksum
  have maxLen : row.incarnation.tx_max_len = 65515#usize := by
    rw [network] at maxEq
    exact (Result.ok_injective maxEq).symm
  have baseBound : row.incarnation.tx_base_sum.val < 137438953472 := by
    have pseudoBound := TcpLayerTopTimersRowEmit.pseudo_const_bound _ pc pseudo
    have srcBound := row.incarnation.ends.local_port.hBounds
    have dstBound := row.incarnation.ends.remote_port.hBounds
    change row.incarnation.tx_base_sum.val =
      pc.val + row.incarnation.ends.local_port.val + row.incarnation.ends.remote_port.val at sumEq
    change row.incarnation.ends.local_port.val < 65536 at srcBound
    change row.incarnation.ends.remote_port.val < 65536 at dstBound
    rw [sumEq]
    omega
  obtain ⟨seqWire, wireSeq, _⟩ := TcpEffect.wire_exists row.incarnation.send.next
  obtain ⟨ackWire, wireAck, _⟩ := TcpEffect.wire_exists row.incarnation.recv.next
  obtain ⟨⟨header, back⟩, split, _, headerLength, setBack⟩ := TableProofs.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      { «end» := 20#usize } out (by rw [outLength]; decide))
  have hdrSize : header.length = 20 := headerLength
  obtain ⟨sum, headerOut, began, beganLen⟩ := TcpLayerSegmentOut.begin_established_total
    row.incarnation.tx_base_sum row.incarnation.tx_max_len row.incarnation.ends.local_port
    row.incarnation.ends.remote_port seqWire ackWire (arrive.ACK ||| arrive.FIN) window none header 0#usize
    baseBound (by rw [maxLen]; decide) hdrSize (by rw [hdrSize, maxLen]; decide)
  obtain ⟨_, beganBytes, sumHolds⟩ := TcpLayerSegmentOut.begin_established_spec
    row.incarnation.ends.network row.incarnation.tx_base_sum pc row.incarnation.tx_max_len
    row.incarnation.ends.local_port row.incarnation.ends.remote_port seqWire ackWire (arrive.ACK ||| arrive.FIN)
    window none header 0#usize sum headerOut pseudo sumEq maxEq began
  have headerOutLen : headerOut.length = 20 := beganLen.trans hdrSize
  have backFull {bytes : Slice U8} (length : bytes.length = 20) : back bytes = bytes := by
    apply Slice.ext
    rw [setBack]
    unfold List.setSlice!
    simp only [List.take_zero, List.nil_append, Nat.zero_add]
    change bytes.val.take (min bytes.length (out.length - 0)) ++
        out.val.drop (min bytes.length (out.length - 0)) = bytes.val
    simp [length, outLength, List.take_of_length_le, List.drop_of_length_le]
  obtain ⟨⟨sealHeader, backSeal⟩, splitSeal, sealView, _, sealBack⟩ := TableProofs.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      { «end» := 20#usize } headerOut (by rw [headerOutLen]; decide))
  have sameSealHeader : sealHeader = headerOut := by
    apply Slice.ext
    rw [sealView]
    simp [List.slice, headerOutLen, List.take_of_length_le]
  obtain ⟨crc, crcRun, crcValue⟩ := TableProofs.ok_of_spec (CodecMeaning.value_holds _ _ sumHolds)
  obtain ⟨sealed, put, sealedBytes⟩ := TableProofs.ok_of_spec
    (TcpSegmentRfc.put16_spec headerOut 16#usize crc (by rw [headerOutLen]; decide))
  have sealedCall : fictionet_proto_tcp.segment.seal sealHeader sum = ok sealed := by
    rw [sameSealHeader, fictionet_proto_tcp.segment.seal, crcRun, Std.bind_ok]
    exact put
  have sealedLen : sealed.length = 20 :=
    (TcpLayerSegmentOut.seal_length headerOut sum sealed (by rw [headerOutLen]; decide)
      (sameSealHeader ▸ sealedCall)).trans headerOutLen
  let written := backSeal sealed
  have writtenLen : written.length = 20 := by
    change (backSeal sealed).val.length = _
    rw [sealBack]
    unfold List.setSlice!
    simp [sealedLen, headerOutLen, List.take_of_length_le, List.drop_of_length_le]
  have builtFlags : built.plan.flags = arrive.ACK ||| arrive.FIN := rfl
  have pureFlags : (built.plan.flags &&& arrive.ACK != 0#u8) = true := by
    rw [builtFlags, arrive.ACK_eq, arrive.FIN_eq]
    decide
  have beganWrite : fictionet_proto_tcp.segment.begin_established row.incarnation.tx_base_sum
      row.incarnation.tx_max_len row.incarnation.ends.local_port row.incarnation.ends.remote_port
      seqWire ackWire built.plan.flags built.window none header (TcpEffect.writeText built) =
      ok (some sum, headerOut) := by
    change fictionet_proto_tcp.segment.begin_established row.incarnation.tx_base_sum
      row.incarnation.tx_max_len row.incarnation.ends.local_port row.incarnation.ends.remote_port
      seqWire ackWire (arrive.ACK ||| arrive.FIN) window none header (UScalar.cast .Usize plan.text) = _
    rw [fin_cast_text]
    exact began
  have write : output.Conn.write bRef bMut eRef eMut row built out = ok (true, written) := by
    refine (TcpEffect.output_write_effect bRef bMut eRef eMut row built out _).mpr ?_
    refine .written (totalLen := 20#usize) ?_ ?_ (.established ordinary (.ack pureFlags wireAck) (.off stamps)
      wireSeq split beganWrite) (.empty_text (fin_cast_text row) ?_ sealedCall)
    · change (20#usize : Usize) + (UScalar.cast .Usize plan.text) = ok 20#usize
      rw [fin_cast_text]
      exact StackDifftest.usize_add_eq _ _ _ rfl
    · exact UScalar.eq_of_val_eq outLength
    · rw [backFull headerOutLen]
      exact splitSeal
  have sendRead : ∃ buf, bRef.as_ref row.send_buffer.storage = ok buf := ⟨_, rfl⟩
  obtain ⟨_, recorded, _, _, wire, seq, ack, flagAck, flagSyn, flagFin, dataLen, _⟩ :=
    TcpLayerSegmentOut.write_facts bRef bMut eRef eMut row built out written
      (by
        change 0 % 2 ^ System.Platform.numBits + 8 ≤ Usize.max
        simp only [Nat.zero_mod, Nat.zero_add]
        rw [Usize.max_def]
        rcases System.Platform.numBits_eq with size | size <;> simp [Usize.numBits, size])
      ⟨pc, pseudo, sumEq⟩ maxEq sendRead write
  have ackSet : recorded.header.flags.ack = true := flagAck.trans (by rw [builtFlags, arrive.ACK_eq, arrive.FIN_eq]; decide)
  refine ⟨built, written, TcpProtoSpec.WireRoundTrip.sent
    (TcpSegmentRfc.netOf row.incarnation.ends.network) recorded, rfl, rfl, build, write, writtenLen,
    wire.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact seq
  · exact ack (by rw [builtFlags, arrive.ACK_eq, arrive.FIN_eq]; decide)
  · exact ackSet
  · exact flagSyn.trans (by rw [builtFlags, arrive.ACK_eq, arrive.FIN_eq]; decide)
  · exact flagFin.trans (by rw [builtFlags, arrive.ACK_eq, arrive.FIN_eq]; decide)
  · have empty : recorded.data = [] := List.length_eq_zero_iff.mp (by simpa [built, plan, loopbackFinPlan] using dataLen)
    simpa [TcpProtoSpec.WireRoundTrip.sent] using empty
  · refine ⟨seqWire, ackWire, wireSeq, wireAck, ?_⟩
    let outgoing := loopbackFinOutgoingWindow row seqWire ackWire window
    let net := row.incarnation.ends.network
    have headerEq : headerOut.val = TcpSegmentRfc.hdrR outgoing [] 20 := by
      rw [beganBytes, hdrSize]
      rfl
    have writtenEq : written.val = sealed.val := by
      change (backSeal sealed).val = sealed.val
      rw [sealBack]
      unfold List.setSlice!
      simp [sealedLen, headerOutLen, List.take_of_length_le, List.drop_of_length_le]
    rw [writtenEq, sealedBytes, headerEq, crcValue]
    have encoded := TcpSegmentRfc.encode_eq net outgoing [] [] [] rfl
      (by simp [outgoing, loopbackFinOutgoingWindow, TcpLayerSegmentOut.estSummary])
      (by simp [outgoing, loopbackFinOutgoingWindow, TcpLayerSegmentOut.estSummary_optBytesR_none]) 20
      (by simp [outgoing, loopbackFinOutgoingWindow, TcpLayerSegmentOut.estSummary_optBytesR_none])
    simpa [net, TcpSegmentRfc.hdrR, headerEq, hdrSize] using encoded

/-- The native writer emits a checksummed twenty-byte FIN|ACK at SND.NXT,
with the current receive acknowledgment, retained receive window, and no
payload. -/
theorem loopback_native_fin_write
    (row : LoopbackTcpRow) (out : Slice U8)
    (recvCap : row.recv_buffer.storage.val.length = 8192)
    (recvEmpty : row.recv_buffer.len = 0#usize)
    (recvEdge : row.incarnation.recv.edge.val = row.incarnation.recv.next.val + 8186)
    (sendMss : row.incarnation.agreed.send_mss = 1460#u64)
    (receiveShift : row.incarnation.agreed.receive_shift = 0#u8)
    (coldClear : (row.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8)
    (stamps : row.incarnation.agreed.stamps = .Off)
    (network : row.incarnation.ends.network = .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
    (checksum : TcpLayerTopInv.TxChecksumAndMtuOk row)
    (outLength : out.length = 20) :
    ∃ (built : output.Built) (written : Slice U8) (seg : TcpProtoSpec.Segment),
      built.plan = loopbackFinPlan row ∧ built.header = 20#usize ∧
      output.Conn.build bRef bMut eRef eMut row (loopbackFinPlan row) = ok (some built) ∧
      output.Conn.write bRef bMut eRef eMut row built out = ok (true, written) ∧
      written.length = 20 ∧
      TcpProtoSpec.decode (TcpSegmentRfc.netOf row.incarnation.ends.network)
        (TcpSegmentRfc.tb written.val) = .ok seg ∧
      seg.header.seq = UInt32.ofNat row.incarnation.send.next.val ∧
      seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val ∧
      seg.header.flags.ack = true ∧ seg.header.flags.syn = false ∧
      seg.header.flags.fin = true ∧ seg.data = [] ∧
      ∃ sequence acknowledgment,
        seq.wire row.incarnation.send.next = ok sequence ∧ seq.wire row.incarnation.recv.next = ok acknowledgment ∧
        TcpSegmentRfc.tb written.val = TcpProtoSpec.WireRoundTrip.encode
          (TcpSegmentRfc.netOf row.incarnation.ends.network)
          (TcpSegmentRfc.segOf (loopbackFinOutgoing row sequence acknowledgment) [] []) := by
  have notSyn : (arrive.ACK ||| arrive.FIN) &&& arrive.SYN = 0#u8 := by
    rw [arrive.ACK_eq, arrive.FIN_eq, arrive.SYN_eq]
    decide
  exact loopback_native_fin_write_window row out 8186#u16
    (loopback_echo_receive_window_field_8186 row _ recvCap (Or.inl recvEmpty) recvEdge sendMss receiveShift notSyn)
    coldClear stamps network checksum outLength

#print axioms loopback_native_fin_write_window
#print axioms loopback_native_fin_write

end StackGlue.Poll

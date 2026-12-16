import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoDataPlan
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeDecode
import TcpLayer.Effect.Output.Write
import TcpLayer.Effect.Seq.Wire
import TcpLayer.Lemmas.Segment.Out.SegmentOutRfc

/-! # Native TCP writer for the six echo octets -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv TcpLayerTopDataRing

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

/-- The six-byte loopback data segment, with its exact native wire fields. -/
def loopbackEchoDataOutgoingWindow (localPort remotePort : U16) (pos ack : U32) (window : U16) :
    fictionet_proto_tcp.segment.Outgoing :=
  { source_port := localPort, destination_port := remotePort,
    sequence := pos, acknowledgment := ack, flags := arrive.ACK ||| arrive.PSH,
    window := window, urgent := 0#u16, options := TcpLayerSegmentOut.estSummary none }

/-- The original first data segment advertises the entire receive buffer. -/
def loopbackEchoDataOutgoing (localPort remotePort : U16) (pos ack : U32) :
    fictionet_proto_tcp.segment.Outgoing :=
  loopbackEchoDataOutgoingWindow localPort remotePort pos ack 8192#u16

private theorem echo_prefix_of_ring
    (tx : ring.Ring (alloc.vec.Vec U8)) (start : tx.start = 0#usize) (len : tx.len = 6#usize)
    (capacity : ((bufLaw vecTcpStorageLaws).view tx.storage).length = 8192)
    (bytes : ringBytes (bufLaw vecTcpStorageLaws) tx = loopbackEchoPayload.val) :
    (((bufLaw vecTcpStorageLaws).view tx.storage).val.take 6) = loopbackEchoPayload.val := by
  let st := (bufLaw vecTcpStorageLaws).view tx.storage
  have cap : st.val.length = 8192 := capacity
  rw [← bytes, ringBytes, start, len]
  change st.val.take 6 = ringSlice st.val 0 6
  apply List.ext_getElem
  · rw [List.length_take, ringSlice_length _ _ _ (by omega), cap]; decide
  · intro i hlo hhi
    have ilt : i < 6 := by
      rw [List.length_take, cap] at hlo
      omega
    have ist : i < st.val.length := by omega
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hlo, ← List.getElem?_eq_getElem hhi,
      ringSlice_getElem? (by omega) ilt, Nat.zero_add, Nat.mod_eq_of_lt ist,
      List.getElem?_take_of_lt ilt]

/-- The actual native writer uses all six queued octets, returning the exact
26-byte TCP encoding for the reached endpoints and wire sequence numbers. -/
theorem loopback_echo_six_bytes_write_window
    {row : LoopbackTcpRow} {localPort remotePort : U16} {sendSeq recvNext : U64}
    (window : U16)
    (endsRead : row.incarnation.ends =
      { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address,
        local_port := localPort, remote_port := remotePort })
    (baseRead : ∃ pc, fictionet_proto_tcp.segment.pseudo_const row.incarnation.ends.network = ok pc ∧
      row.incarnation.tx_base_sum.val = pc.val + localPort.val + remotePort.val)
    (maxRead : fictionet_proto_tcp.segment.max_segment_len row.incarnation.ends.network =
      ok row.incarnation.tx_max_len)
    (sendUna : row.incarnation.send.una = sendSeq) (recvNextEq : row.incarnation.recv.next = recvNext)
    (stampsOff : row.incarnation.agreed.stamps = .Off)
    (txWarm : row.incarnation.cold_mask &&& conn.COLD_TX = 0#u8)
    (tx : ring.Ring (alloc.vec.Vec U8)) (start : tx.start = 0#usize) (len : tx.len = 6#usize)
    (capacity : ((bufLaw vecTcpStorageLaws).view tx.storage).length = 8192)
    (wf : RingWf (bufLaw vecTcpStorageLaws) tx)
    (bytes : ringBytes (bufLaw vecTcpStorageLaws) tx = loopbackEchoPayload.val)
    (out : Slice U8) (outLen : out.length = 26) :
    let queued := { row with owes := true, send_buffer := tx }
    let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
    let built : output.Built := { plan := plan, header := 20#usize, window := window }
    ∃ pos ack out',
      seq.wire sendSeq = ok pos ∧ seq.wire recvNext = ok ack ∧
      output.Conn.write bRef bMut eRef eMut queued built out = ok (true, out') ∧ out'.length = 26 ∧
      TcpSegmentRfc.tb out'.val = TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (TcpSegmentRfc.segOf (loopbackEchoDataOutgoingWindow localPort remotePort pos ack window) [] loopbackEchoPayload.val) := by
  let queued := { row with owes := true, send_buffer := tx }
  let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
  let built : output.Built := { plan := plan, header := 20#usize, window := window }
  let net := fictionet_proto_tcp.segment.Network.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address
  obtain ⟨pos, posWire, _⟩ := TcpEffect.wire_exists sendSeq
  obtain ⟨ack, ackWire, _⟩ := TcpEffect.wire_exists recvNext
  let outgoing := loopbackEchoDataOutgoingWindow localPort remotePort pos ack window
  obtain ⟨⟨hdr, putHdr⟩, sliceHdr, _, hdrLen, putHdrVal⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := 20#usize } out
      (by simp [outLen]))
  have hdrLen20 : hdr.length = 20 := hdrLen
  obtain ⟨pc, pcRun, base⟩ := baseRead
  have ends : row.incarnation.ends =
      { network := net, local_port := localPort, remote_port := remotePort } := endsRead
  rw [ends] at pcRun
  have pcBound : pc.val < 2 ^ 34 := by
    obtain ⟨p0, run, bound⟩ := loopback_v4_pseudo_const
    exact (show p0 = pc from Library.ok_inj (run.symm.trans pcRun)) ▸ bound
  have localBound : localPort.val < 2 ^ 16 := localPort.hBounds
  have remoteBound : remotePort.val < 2 ^ 16 := remotePort.hBounds
  have baseBound : row.incarnation.tx_base_sum.val < 137438953472 := by omega
  have maxRun : fictionet_proto_tcp.segment.max_segment_len net = ok row.incarnation.tx_max_len := by
    have run := maxRead
    change fictionet_proto_tcp.segment.max_segment_len row.incarnation.ends.network = _ at run
    rw [ends] at run
    exact run
  have maxField : row.incarnation.tx_max_len = 65515#usize := by
    have concrete : fictionet_proto_tcp.segment.max_segment_len net = ok 65515#usize := by
      unfold net fictionet_proto_tcp.segment.max_segment_len
      rfl
    exact Library.ok_inj (maxRun.symm.trans concrete)
  obtain ⟨sum, hdr', beginHdr, hdr'Len⟩ :=
    TcpLayerSegmentOut.begin_established_total row.incarnation.tx_base_sum row.incarnation.tx_max_len
      localPort remotePort pos ack (arrive.ACK ||| arrive.PSH) window none hdr 6#usize
      baseBound (by rw [maxField]; decide) hdrLen20 (by rw [hdrLen20, maxField]; decide)
  have hdr'Len20 : hdr'.length = 20 := hdr'Len.trans hdrLen20
  obtain ⟨_, hdr'Val, holds⟩ := TcpLayerSegmentOut.begin_established_spec net
    row.incarnation.tx_base_sum pc row.incarnation.tx_max_len localPort remotePort pos ack
    (arrive.ACK ||| arrive.PSH) window none hdr 6#usize sum hdr' pcRun base maxRun beginHdr
  have hdrExact : hdr'.val = TcpSegmentRfc.hdrR outgoing [] 20 := by
    rw [hdr'Val, hdrLen20]
    rfl
  let mid := putHdr hdr'
  have midLen : mid.length = 26 := by
    change mid.val.length = 26
    change (putHdr hdr').val.length = 26
    rw [putHdrVal, setSlice_length]
    exact outLen
  obtain ⟨⟨body, putBody⟩, sliceBody, _, bodyLen, putBodyVal⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := 20#usize } mid
      (by simp [midLen]))
  have bodyLen6 : body.length = 6 := by simpa [midLen] using bodyLen
  obtain ⟨sum', body', copy, body'Len, fold⟩ :=
    copy_text_total eRef eMut (bufLaw vecTcpStorageLaws) queued sum 0#usize body wf
      (by change 0 + body.length ≤ tx.len.val; rw [bodyLen6, len]; decide)
      (by rw [bodyLen6]; scalar_tac)
  have body'Len6 : body'.length = 6 := body'Len.trans bodyLen6
  have payloadExact : body'.val = loopbackEchoPayload.val := by
    obtain ⟨st, read, got, _, _⟩ := TcpLayerSegmentOut.copy_text_facts bRef bMut eRef eMut
      queued sum 0#usize body sum' body' (by rw [bodyLen6]; scalar_tac) copy
    have same : st = (bufLaw vecTcpStorageLaws).view tx.storage :=
      Library.ok_inj (read.symm.trans ((bufLaw vecTcpStorageLaws).as_ref tx.storage))
    subst st
    have start' : queued.send_buffer.start = 0#usize := start
    rw [got, start', bodyLen6]
    have take := echo_prefix_of_ring tx start len capacity bytes
    have zero : (0#usize).val = 0 := rfl
    simp only [zero, Nat.zero_add, capacity, show (0 : Nat) < 8192 by decide, ↓reduceIte,
      List.drop_zero]
    rw [List.take_append_of_le_length (show 6 ≤ ((bufLaw vecTcpStorageLaws).view tx.storage).val.length by
      change 6 ≤ ((bufLaw vecTcpStorageLaws).view tx.storage).length
      rw [capacity]; decide)]
    exact take
  let filled := putBody body'
  have hdrBytes : hdr'.val.length = 20 := hdr'Len20
  have bodyBytes : body'.val.length = 6 := body'Len6
  have outBytes : out.val.length = 26 := outLen
  have midVal : mid.val = hdr'.val ++ out.val.drop 20 := by
    change (putHdr hdr').val = _
    rw [putHdrVal, TcpSegmentRfc.setSlice_zero _ _ (by omega), hdrBytes]
  have filledVal : filled.val = hdr'.val ++ body'.val := by
    change (putBody body').val = _
    rw [putBodyVal, midVal]
    change ((hdr'.val ++ out.val.drop 20).setSlice! 20 body'.val) = _
    rw [CodecMeaning.setSlice_eq _ _ _ (by rw [List.length_append, List.length_drop, hdrBytes, bodyBytes, outBytes]),
      List.take_left' hdrBytes,
      List.drop_eq_nil_of_le (by rw [List.length_append, List.length_drop, hdrBytes, bodyBytes, outBytes]),
      List.append_nil]
  have filledLen : filled.length = 26 := by
    change filled.val.length = 26
    rw [filledVal, List.length_append]
    exact congrArg₂ Nat.add hdr'Len20 body'Len6
  obtain ⟨⟨sealHdr, putSeal⟩, sliceSeal, sealHdrVal, sealHdrLen, putSealVal⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := 20#usize } filled
      (by simp [filledLen]))
  have sealHdrEq : sealHdr = hdr' := by
    apply Slice.ext
    rw [sealHdrVal, filledVal]
    simp [List.slice, hdr'Len20]
  have holds' := CodecMeaning.holds_foldl body'.val sum _ holds
  rw [← fold] at holds'
  obtain ⟨check, checkRun, checkVal⟩ := Library.ok_of_spec (CodecMeaning.value_holds _ _ holds')
  obtain ⟨sealed, put16, sealedVal⟩ := Library.ok_of_spec
    (TcpSegmentRfc.put16_spec sealHdr 16#usize check (by simp [sealHdrLen]))
  have sealRun : fictionet_proto_tcp.segment.seal sealHdr sum' = ok sealed := by
    unfold fictionet_proto_tcp.segment.seal
    rw [checkRun, Std.bind_ok]
    exact put16
  have sealedLen : sealed.length = 20 := by
    rw [TcpLayerSegmentOut.seal_length _ _ _ (by simp [sealHdrLen]) sealRun]
    exact sealHdrLen
  let out' := putSeal sealed
  have out'Val : out'.val = sealed.val ++ body'.val := by
    change (putSeal sealed).val = _
    have sealedBytes : sealed.val.length = 20 := sealedLen
    rw [putSealVal, filledVal, TcpSegmentRfc.setSlice_zero _ _ (by simp [sealedBytes, hdrBytes, bodyBytes]),
      sealedBytes, List.drop_left' hdrBytes]
  have out'Len : out'.length = 26 := by
    change out'.val.length = 26
    rw [out'Val, List.length_append]
    exact congrArg₂ Nat.add sealedLen body'Len6
  have cast : TcpEffect.writeText built = 6#usize := by
    change UScalar.cast .Usize (6#u64 : U64) = 6#usize
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]
    change 6 % 2 ^ UScalarTy.Usize.numBits = 6
    apply Nat.mod_eq_of_lt
    rcases System.Platform.numBits_eq with n | n <;> simp [UScalarTy.numBits, n]
  have notFull : output.Conn.needs_full_header bRef bMut eRef eMut queued built.plan = ok false := by
    have masked : queued.incarnation.cold_mask &&& conn.COLD_TX = 0#u8 := txWarm
    rw [TcpEffect.needs_full_header_val, masked]
    dsimp only [built, plan]
    unfold arrive.ACK arrive.PSH arrive.SYN
    rfl
  have ofs : seq.sub0 built.plan.seq queued.incarnation.send.una = ok 0#u64 := by
    have una : queued.incarnation.send.una = sendSeq := sendUna
    rw [TcpEffect.sub0_eq, una]
    congr 1
    exact UScalar.eq_of_val_eq (by rw [Library.u64_saturating_sub_val, Nat.sub_self]; rfl)
  refine ⟨pos, ack, out', posWire, ackWire, ?_, out'Len, ?_⟩
  · apply (TcpEffect.output_write_effect bRef bMut eRef eMut queued built out (true, out')).2
    refine .written (sum0 := sum) (out1 := mid) (by rw [cast]; exact StackDifftest.usize_add_eq 20#usize 6#usize 26#usize rfl)
      (UScalar.eq_of_val_eq (by rw [Slice.len_val, outLen]; rfl)) ?_ ?_
    · refine .established notFull (.ack (by dsimp only [built, plan]; unfold arrive.ACK arrive.PSH; decide)
        (by have next : queued.incarnation.recv.next = recvNext := recvNextEq; rw [next]; exact ackWire))
        (.off stampsOff) posWire sliceHdr ?_
      change fictionet_proto_tcp.segment.begin_established row.incarnation.tx_base_sum
        row.incarnation.tx_max_len row.incarnation.ends.local_port row.incarnation.ends.remote_port pos ack
        (arrive.ACK ||| arrive.PSH) window none hdr (TcpEffect.writeText built) =
          ok (some sum, hdr')
      rw [ends, cast]
      exact beginHdr
    · refine .with_text (by rw [cast]; decide) ofs sliceBody ?_ sliceSeal sealRun
      have zero : UScalar.cast .Usize (0#u64 : U64) = 0#usize :=
        UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; rfl)
      rw [zero]
      exact copy
  · rw [out'Val, sealedVal, sealHdrEq, hdrExact, checkVal, payloadExact]
    have encoded := TcpSegmentRfc.encode_eq net outgoing [] [] loopbackEchoPayload.val rfl
      (by simp [outgoing, loopbackEchoDataOutgoingWindow, TcpLayerSegmentOut.estSummary])
      (by simp [outgoing, loopbackEchoDataOutgoingWindow, TcpLayerSegmentOut.estSummary_optBytesR_none]) 20
      (by simp [outgoing, loopbackEchoDataOutgoingWindow, TcpLayerSegmentOut.estSummary_optBytesR_none])
    have payloadLen : loopbackEchoPayload.val.length = 6 := loopbackEchoPayload_len
    simpa [net, outgoing, TcpSegmentRfc.hdrR, hdrLen20, hdrExact, payloadExact, payloadLen] using encoded

/-- The actual native writer uses all six queued octets, returning the exact
26-byte TCP encoding for the reached endpoints and wire sequence numbers. -/
theorem loopback_echo_six_bytes_write_fast
    {row : LoopbackTcpRow} {localPort remotePort : U16} {sendSeq recvNext : U64}
    (endsRead : row.incarnation.ends =
      { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address,
        local_port := localPort, remote_port := remotePort })
    (baseRead : ∃ pc, fictionet_proto_tcp.segment.pseudo_const row.incarnation.ends.network = ok pc ∧
      row.incarnation.tx_base_sum.val = pc.val + localPort.val + remotePort.val)
    (maxRead : fictionet_proto_tcp.segment.max_segment_len row.incarnation.ends.network =
      ok row.incarnation.tx_max_len)
    (sendUna : row.incarnation.send.una = sendSeq) (recvNextEq : row.incarnation.recv.next = recvNext)
    (stampsOff : row.incarnation.agreed.stamps = .Off)
    (txWarm : row.incarnation.cold_mask &&& conn.COLD_TX = 0#u8)
    (tx : ring.Ring (alloc.vec.Vec U8)) (start : tx.start = 0#usize) (len : tx.len = 6#usize)
    (capacity : ((bufLaw vecTcpStorageLaws).view tx.storage).length = 8192)
    (wf : RingWf (bufLaw vecTcpStorageLaws) tx)
    (bytes : ringBytes (bufLaw vecTcpStorageLaws) tx = loopbackEchoPayload.val)
    (out : Slice U8) (outLen : out.length = 26) :
    let queued := { row with owes := true, send_buffer := tx }
    let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
    let built : output.Built := { plan := plan, header := 20#usize, window := 8192#u16 }
    ∃ pos ack out',
      seq.wire sendSeq = ok pos ∧ seq.wire recvNext = ok ack ∧
      output.Conn.write bRef bMut eRef eMut queued built out = ok (true, out') ∧ out'.length = 26 ∧
      TcpSegmentRfc.tb out'.val = TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (TcpSegmentRfc.segOf (loopbackEchoDataOutgoing localPort remotePort pos ack) [] loopbackEchoPayload.val) :=
  loopback_echo_six_bytes_write_window 8192#u16 endsRead baseRead maxRead sendUna recvNextEq stampsOff
    txWarm tx start len capacity wf bytes out outLen

/-- The actual native writer uses all six queued octets, returning the exact
26-byte TCP encoding for the reached endpoints and wire sequence numbers. -/
theorem loopback_echo_six_bytes_write
    {row : LoopbackTcpRow} {localPort remotePort : U16} {sendSeq recvNext : U64}
    (est : LoopbackTcpEstablishedRowFields row localPort remotePort sendSeq recvNext)
    (tx : ring.Ring (alloc.vec.Vec U8)) (start : tx.start = 0#usize) (len : tx.len = 6#usize)
    (capacity : ((bufLaw vecTcpStorageLaws).view tx.storage).length = 8192)
    (wf : RingWf (bufLaw vecTcpStorageLaws) tx)
    (bytes : ringBytes (bufLaw vecTcpStorageLaws) tx = loopbackEchoPayload.val)
    (out : Slice U8) (outLen : out.length = 26) :
    let queued := { row with owes := true, send_buffer := tx }
    let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
    let built : output.Built := { plan := plan, header := 20#usize, window := 8192#u16 }
    ∃ pos ack out',
      seq.wire sendSeq = ok pos ∧ seq.wire recvNext = ok ack ∧
      output.Conn.write bRef bMut eRef eMut queued built out = ok (true, out') ∧ out'.length = 26 ∧
      TcpSegmentRfc.tb out'.val = TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (TcpSegmentRfc.segOf (loopbackEchoDataOutgoing localPort remotePort pos ack) [] loopbackEchoPayload.val) :=
  loopback_echo_six_bytes_write_fast est.ends est.txBaseSum est.txMaxLen est.sendUna
    est.recvNextEq est.stampsOff (by rw [est.coldMask, conn.COLD_TX_eq]; decide)
    tx start len capacity wf bytes out outLen

#print axioms loopback_echo_six_bytes_write_window
#print axioms loopback_echo_six_bytes_write_fast
#print axioms loopback_echo_six_bytes_write

end StackGlue.Poll

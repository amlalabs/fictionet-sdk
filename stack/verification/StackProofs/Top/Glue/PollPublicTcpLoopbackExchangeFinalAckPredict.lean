import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeFinalAckTail
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeFinalAckQuiet
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeFinalAckWire
import TcpLayer.Effect.Seq.Reached

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_tcp
open StackEffect.StorageSliceVec
open TcpLayerTopHandshakeDiscardedHelpers

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst
private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

variable {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource}
  {id : U32} {tcpKey udpKey : Array U8 32#usize}
  {f : BareIpLoopbackTcpPairFixture sources ports loopbackZeroInstant id tcpKey udpKey}
  {serverPort clientPort : U16} {hPortsNe : serverPort ≠ clientPort}
  {opened : BareIpLoopbackTcpOpenedState f serverPort clientPort}
  {p1 : BareIpLoopbackPoll1SynOutcome opened}

private theorem refreshed_shift {before refreshed : LoopbackTcpRow}
    (h : conn.Conn.refresh_cold_mask bRef bMut eRef eMut before = ok refreshed) :
    refreshed.incarnation.agreed.send_shift = before.incarnation.agreed.send_shift := by
  obtain ⟨_, mask⟩ := TcpLayerTier1.refresh_cold_mask_eq bRef bMut eRef eMut before
  rw [Result.ok_injective (h.symm.trans mask)]

private theorem ack_opened_shift {row opening : LoopbackTcpRow} {seg : arrive.Seg} {ack : U64}
    (h : TcpEffect.ArriveAckWithOpened bRef bMut eRef eMut row seg ack opening) :
    opening.incarnation.agreed.send_shift = row.incarnation.agreed.send_shift := by
  cases h with
  | kept => rfl
  | ackOfSyn due run =>
      have e := TcpEffect.ack_of_syn_to_run bRef bMut eRef eMut run
      cases e <;> rename_i refresh
      all_goals exact (refreshed_shift refresh).trans rfl

private theorem final_ack_native_checksum {bytes : Slice U8} {clientSeq serverAck : U32}
    (h : LoopbackFinalAckWireFields bytes serverPort clientPort clientSeq serverAck) :
    ∃ (pc i17 i19 i22 i24 i26 i28 i30 hdrTotal : U64) (sum : fictionet_codec.checksum.Internet),
      fictionet_proto_tcp.segment.pseudo_const loopbackFinalAckNet = ok pc ∧
      pc + core.convert.num.FromU64U16.from serverPort = ok i17 ∧
      i17 + core.convert.num.FromU64U16.from clientPort = ok i19 ∧
      i19 + UScalar.cast .U64 (Slice.len bytes) = ok i22 ∧
      i22 + core.convert.num.FromU64U32.from clientSeq = ok i24 ∧
      i24 + core.convert.num.FromU64U32.from serverAck = ok i26 ∧
      i26 + core.convert.num.FromU64U32.from h.offsetFlagsWindowWord = ok i28 ∧
      i28 + core.convert.num.FromU64U32.from h.checksumWord = ok i30 ∧
      i30 + 0#u64 = ok hdrTotal ∧
      fictionet_codec.checksum.Internet.of_total hdrTotal = ok sum ∧
      fictionet_codec.checksum.Internet.value sum = ok 0#u16 := by
  have hs := h.size
  obtain ⟨pc, pseudo, pcBound⟩ := loopback_v4_pseudo_const
  have pcBound' : pc.val < 2 ^ 36 := by omega
  obtain ⟨i17, i19, addLocal, addRemote, baseVal⟩ := ends_sum_spec pc serverPort clientPort pcBound'
  have txVal := baseVal.trans
    (congrArg₂ (fun dst src : U16 => pc.val + dst.val + src.val) h.destination.symm h.source.symm)
  obtain ⟨w0, h0, h0v, _⟩ := be32_mod bytes 0#usize 0 rfl (by omega)
  obtain ⟨w1, h1, _, h1m⟩ := be32_mod bytes 4#usize 4 rfl (by omega)
  obtain ⟨w2, h2, _, h2m⟩ := be32_mod bytes 8#usize 8 rfl (by omega)
  obtain ⟨w3, h3, _, h3m⟩ := be32_mod bytes 12#usize 12 rfl (by omega)
  obtain ⟨w4, h4, _, h4m⟩ := be32_mod bytes 16#usize 16 rfl (by omega)
  obtain rfl := Result.ok_injective (h0.symm.trans h.ports)
  have seqM := Result.ok_injective (h1.symm.trans h.sequence)
  have ackM := Result.ok_injective (h2.symm.trans h.acknowledgment)
  have flagM := Result.ok_injective (h3.symm.trans h.flagsWindow)
  have sumM := Result.ok_injective (h4.symm.trans h.sum)
  rw [seqM] at h1m
  rw [ackM] at h2m
  rw [flagM] at h3m
  rw [sumM] at h4m
  have hi1 : h.src16Word.val = h.dstSrcWord.val >>> (16#i32 : I32).toNat := by
    obtain ⟨q, hq, hqVal, _⟩ := Library.ok_of_spec
      (UScalar.ShiftRight_IScalar_spec h.dstSrcWord 16#i32 (by decide) (by decide))
    rw [← Result.ok_injective (hq.symm.trans h.sourceShift)]
    exact hqVal
  obtain ⟨i22, i24, i26, i28, i30, hdrTotal, sum, h22, h24, h26, h28, h30, hTotal, hSum, holds⟩ :=
    predicted_hdr_total_spec loopbackFinalAckNet bytes pc i19 h.dstSrcWord h.src16Word clientSeq
      serverAck h.offsetFlagsWindowWord h.checksumWord 0#u64 20#usize
      (by omega) (by omega) pseudo pcBound' txVal h0v hi1 h1m h2m h3m h4m
      (by decide) (by
        change (0 : Nat) % 65535 =
          (Wire.words16 ((bytes.val.drop 20).take (20 - 20))).sum % 65535
        simp [Wire.words16]) (by rw [hs]; decide) (Or.inl rfl)
  have whole : bytes.val.take (20#usize : Usize).val = bytes.val :=
    List.take_of_length_le (by change bytes.length ≤ 20; omega)
  rw [whole] at holds
  obtain ⟨v, hv, _⟩ := Library.ok_of_spec (CodecMeaning.value_spec sum)
  have valid : v = 0#u16 :=
    (holds_value_iff_checksumOk loopbackFinalAckNet bytes (by omega)
      (by rw [hs]; decide) sum v holds hv).mpr h.checksum
  exact ⟨pc, i17, i19, i22, i24, i26, i28, i30, hdrTotal, sum, pseudo, addLocal, addRemote,
    h22, h24, h26, h28, h30, hTotal, hSum, valid ▸ hv⟩

/-- The native TCP state-prediction core consumes the exact final ACK on the
server slot of the reached pair, writes the established row, and preserves the
client slot. -/
theorem bare_ip_loopback_tcp_predict_final_ack_with_timers
    (pre : LoopbackFinalAckServerPredecessor serverPort clientPort)
    (fields : BareIpLoopbackServerSynAckFields pre.serverBefore pre.serverAfter
      pre.srvNext64)
    (storage : BareIpLoopbackServerAckStorage pre.serverAfter)
    (early : pre.serverAfter.early.len = 0#usize)
    (keepAlive : pre.serverAfter.incarnation.last_keep_alive = seq.FAR)
    (host : AppVecTcpHost) (client : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    (rows : host.rows = loopbackSynTable pre.serverAfter client extra)
    (bytes : Slice U8) (ackWire : U32)
    (wire : LoopbackFinalAckWireFields bytes serverPort clientPort pre.cliAck32 ackWire)
    (ackEq : UInt32.ofNat ackWire.val = UInt32.ofNat pre.srvNext64.val) :
    ∃ server : LoopbackTcpRow,
      Tcp.take_predicted_state_ack vecTcpMemory host 0#usize bytes 0#u64 =
        ok (some (.Row 0#usize), { host with rows := loopbackSynTable server client extra }) ∧
      server.incarnation.state = .Established ∧
      server.incarnation.send.una = pre.srvNext64 ∧
      server.incarnation.send.max = pre.srvNext64 ∧
      server.incarnation.recv.next = pre.cliNext64 ∧
      server.reports.pending = false ∧ LoopbackFinalAckServerQuiet server ∧
      LoopbackFinalAckServerTimers server serverPort clientPort := by
  let row := pre.serverAfter
  let back := fun next : Option LoopbackTcpRow =>
    alloc.vec.Vec.mk ((loopbackSynTable row client extra).slice.set_opt 0#usize next)
  have selected : tcpRows.row_mut host.rows 0#usize = ok (some row, back) := by
    rw [rows, loopback_vec_row_mut]
    cases extra <;> rfl
  obtain ⟨opening, advanced, finalRow, u, lifted, openRun, advance, wnd, after, unsent, finalEq,
    state, una, max, recv, noReport, quiet, wakeFar, retainedKeepAlive, data⟩ :=
    bare_ip_loopback_tcp_server_final_ack_tail_timer_frame pre fields
      storage wire.seg wire.segSequence (by rw [wire.segAck]; exact ackEq) wire.segStamps
  have hClock : ({ row with now := if (0#u64 : U64) > row.now then 0#u64 else row.now } :
      LoopbackTcpRow) = row := by
    rw [ite_eq_right (by change ¬ (0#u64 : U64) > pre.serverAfter.now; rw [fields.now]; decide)]
  have openFromClock : TcpEffect.ArriveAckWithOpened bRef bMut eRef eMut
      { row with now := if (0#u64 : U64) > row.now then 0#u64 else row.now }
      wire.seg pre.srvNext64 opening := hClock.symm ▸ openRun
  have offered : (core.convert.num.FromU64U16.from wire.seg.window <<<
      opening.incarnation.agreed.send_shift) = ok (core.convert.num.FromU64U16.from wire.seg.window) := by
    rw [ack_opened_shift openRun, fields.sendShift, wire.segWindow]
    obtain ⟨n, shift, val⟩ := Library.ok_of_spec
      (U64.ShiftLeft_spec (core.convert.num.FromU64U16.from 8192#u16) 0#u8 (by decide))
    rwa [show n = core.convert.num.FromU64U16.from 8192#u16 from
      UScalar.eq_of_val_eq (by
        rw [val.1]
        change (8192 : Nat) <<< 0 % U64.size = 8192
        rw [Nat.shiftLeft_zero, Nat.mod_eq_of_lt (by scalar_tac)])] at shift
  have fresh : row.incarnation.send.una < pre.srvNext64 := by
    change pre.serverAfter.incarnation.send.una.val < pre.srvNext64.val
    rw [pre.afterUna, pre.srvNextVal]
    omega
  obtain ⟨nextHost, tail, nextEq⟩ :=
    TcpLayerTopDataTakePredictedStateAckTail.take_predicted_state_ack_tail vecTcpMemory
      host back 0#usize row opening advanced advanced advanced finalRow row.incarnation.state
      row.incarnation.idle row.incarnation.agreed 0#u64 pre.cliAck32 wire.seg.window
      pre.srvNext64 (core.convert.num.FromU64U16.from wire.seg.window) .Go wire.seg
      rfl rfl rfl wire.segSequence rfl fresh openFromClock offered advance wnd after
      (.inl ⟨rfl, u, unsent, finalEq⟩)
  obtain ⟨pc, i17, i19, i22, i24, i26, i28, i30, total, sum, pseudo, addLocal, addRemote,
    h22, h24, h26, h28, h30, hTotal, hSum, hValue⟩ := final_ack_native_checksum wire
  have hSize : Slice.len bytes = 20#usize :=
    UScalar.eq_of_val_eq (by rw [Slice.len_val, wire.size]; rfl)
  have hReached : seq.reached row.incarnation.timers.wake 0#u64 = ok false := by
    change seq.reached pre.serverAfter.incarnation.timers.wake 0#u64 = ok false
    rw [pre.afterWake, TcpLayerTier1.reached_eq_le_lt]
    simp [show ¬ (1000#u64 : U64) ≤ 0#u64 by decide]
  have rowWire : seq.wire row.incarnation.recv.next = ok pre.cliAck32 := by
    change seq.wire pre.serverAfter.incarnation.recv.next = ok pre.cliAck32
    rw [pre.afterRecvNext]
    exact pre.cliAckWire
  have aEq : ({ row.incarnation.agreed with stamps := .Off } : conn.Agreed) =
      row.incarnation.agreed := by
    change ({ pre.serverAfter.incarnation.agreed with stamps := .Off } : conn.Agreed) =
      pre.serverAfter.incarnation.agreed
    rw [← fields.stamps]
  have hLift : seq.lift_seq row.incarnation.send.una ackWire = ok pre.srvNext64 := by
    rwa [wire.segAck] at lifted
  have serverData : LoopbackFinalAckServerTimers finalRow serverPort clientPort := by
    refine {
      wakeFar := wakeFar
      lastKeepAliveFar := retainedKeepAlive.trans keepAlive
      ends := data.ends.trans pre.afterEnds
      idle := data.idle.trans fields.idle
      sendWindow := ?_
      sendFin := data.sendFin
      recvEdge := ?_
      sendShift := (congrArg conn.Agreed.send_shift data.agreed).trans fields.sendShift
      stamps := (congrArg conn.Agreed.stamps data.agreed).trans fields.stamps
      txBaseSum := ?_
      txMaxLen := ?_
      recvBufStart := (congrArg ring.Ring.start data.recvBuffer).trans fields.recvBufStart
      recvBufStorage := (congrArg ring.Ring.storage data.recvBuffer).trans fields.recvBufStorage
      recvBufLen := (congrArg ring.Ring.len data.recvBuffer).trans fields.recvBufLen
      earlyLen := (congrArg assemble.Runs.len data.early).trans early
      reportsPending := noReport
      reports := data.reports.trans pre.afterReports
      recvFin := by rw [data.recv]; exact fields.recvFin
      hotMask := data.hotMask wire.segWindow
      reply := data.reply wire.segWindow
      ordinary := quiet.ordinary }
    · rw [data.sendWindow, wire.segWindow]
      rfl
    · rw [data.recv]
      exact fields.recvEdgeOffset
    · rw [data.ends, data.txBase]
      exact fields.txBaseSum
    · rw [data.ends, data.txMax]
      exact fields.txMaxLen
  refine ⟨finalRow, ?_, state, una, max, recv, noReport, quiet, serverData⟩
  have finalHost : nextHost = { host with rows := loopbackSynTable finalRow client extra } := by
    rw [nextEq, noReport, Bool.or_false]
    cases extra <;> rfl
  have hMul : (5#usize * 4#usize : Result Usize) = ok 20#usize := by
    obtain ⟨n, run, val⟩ := Library.ok_of_spec
      (Usize.mul_spec (x := 5#usize) (y := 4#usize) (by scalar_tac))
    rwa [show n = 20#usize from UScalar.eq_of_val_eq (by simpa using val)] at run

  have hShort : ¬ Slice.len bytes < fictionet_proto_tcp.segment.FIXED_LEN := by
    rw [hSize]
    unfold fictionet_proto_tcp.segment.FIXED_LEN
    exact lt_irrefl _
  have hMask : arrive.ACK &&&
      (arrive.SYN ||| arrive.RST ||| arrive.FIN ||| arrive.URG ||| arrive.ECE ||| arrive.CWR |||
        arrive.ACK) = arrive.ACK := by
    unfold arrive.ACK arrive.SYN arrive.RST arrive.FIN arrive.URG arrive.ECE arrive.CWR
    decide
  have hWindow64 : (8192#u64 : U64) > 0#u64 := by decide
  have hWindow16 : (8192#u16 : U16) > 0#u16 := by decide
  have hOffset : ¬ (5#usize : Usize) = 8#usize := by decide
  rw [← finalHost, TcpEffect.Tcp.take_predicted_state_ack_eq]
  simp only [hShort, ↓reduceIte, wire.sequence,
     wire.acknowledgment, wire.flagsWindow, wire.offsetShift, wire.flagsShift, wire.offset, wire.flags,
     wire.window, wire.sum, Std.bind_ok, lift, hMul,
     selected, Std.uncurry_apply_pair, Prod.casesOn]
  have rState : row.incarnation.state = .SynReceived := pre.afterState
  have rIdle : row.incarnation.idle = .Off := fields.idle
  have rStamps : row.incarnation.agreed.stamps = .Off := fields.stamps
  have rWindow : row.incarnation.send.window = 8192#u64 := fields.sendWindow
  have rEnds : row.incarnation.ends =
      { network := loopbackFinalAckNet, local_port := serverPort, remote_port := clientPort } :=
    pre.afterEnds
  have rMax : row.incarnation.send.max = pre.srvNext64 := pre.afterMax
  have rTw : row.incarnation.tw_at_far = false := pre.afterTwAtFar
  have rEarly : row.early.len = 0#usize := early
  have rKeep : row.incarnation.last_keep_alive = seq.FAR := keepAlive
  rw [hSize] at h22
  simp only [rState, rIdle, rStamps, rWindow, rMax, rTw, rEarly, rKeep, hReached, rowWire, Std.bind_ok,
    hSize, hMask, hWindow64, hWindow16, hOffset, decide_true, decide_false, decide_eq_true,
    decide_eq_false, Bool.true_and, Bool.false_or, Bool.and_true, Bool.not_false, Bool.and_false,
    Bool.not_true, Bool.or_true, ↓reduceIte, aEq, hLift, fresh, rEnds, pseudo, addLocal, addRemote,
    h22, h24, h26, h28, h30, hTotal, hSum, hValue, Std.uncurry_apply_pair, Prod.casesOn]
  simp only [Bool.true_or, Bool.false_eq_true, not_false_eq_true, decide_true, le_refl,
    bne_self_eq_false, Bool.true_and, ↓reduceIte]
  simp only [rState, rIdle, wire.segWindow, wire.segStamps, rEnds, rTw, rKeep, Bool.true_or,
    ↓reduceIte, lift, Std.bind_ok, Std.uncurry_apply_pair] at tail
  convert tail using 30

theorem bare_ip_loopback_tcp_predict_final_ack_quiet_in_table
    (pre : LoopbackFinalAckServerPredecessor serverPort clientPort)
    (fields : BareIpLoopbackServerSynAckFields pre.serverBefore pre.serverAfter
      pre.srvNext64)
    (storage : BareIpLoopbackServerAckStorage pre.serverAfter)
    (early : pre.serverAfter.early.len = 0#usize)
    (keepAlive : pre.serverAfter.incarnation.last_keep_alive = seq.FAR)
    (host : AppVecTcpHost) (client : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    (rows : host.rows = loopbackSynTable pre.serverAfter client extra)
    (bytes : Slice U8) (ackWire : U32)
    (wire : LoopbackFinalAckWireFields bytes serverPort clientPort pre.cliAck32 ackWire)
    (ackEq : UInt32.ofNat ackWire.val = UInt32.ofNat pre.srvNext64.val) :
    ∃ server : LoopbackTcpRow,
      Tcp.take_predicted_state_ack vecTcpMemory host 0#usize bytes 0#u64 =
        ok (some (.Row 0#usize), { host with rows := loopbackSynTable server client extra }) ∧
      server.incarnation.state = .Established ∧
      server.incarnation.send.una = pre.srvNext64 ∧
      server.incarnation.send.max = pre.srvNext64 ∧
      server.incarnation.recv.next = pre.cliNext64 ∧
      server.reports.pending = false ∧ LoopbackFinalAckServerQuiet server := by
  obtain ⟨server, native, state, una, max, recv, noReport, quiet, _⟩ :=
    bare_ip_loopback_tcp_predict_final_ack_with_timers pre fields storage early keepAlive host client
      extra rows bytes ackWire wire ackEq
  exact ⟨server, native, state, una, max, recv, noReport, quiet⟩

theorem bare_ip_loopback_tcp_predict_final_ack_quiet
    (p2 : BareIpLoopbackPoll2SynAckOutcome hPortsNe p1)
    (fields : BareIpLoopbackServerSynAckFields p2.serverSynRcvd p2.synAckTx.serverAfter
      p2.synAckTx.srvNext64)
    (storage : BareIpLoopbackServerAckStorage p2.synAckTx.serverAfter)
    (early : p2.synAckTx.serverAfter.early.len = 0#usize)
    (keepAlive : p2.synAckTx.serverAfter.incarnation.last_keep_alive = seq.FAR)
    (host : AppVecTcpHost) (client : LoopbackTcpRow)
    (rows : host.rows = loopbackTwoTcpRows p2.synAckTx.serverAfter client)
    (bytes : Slice U8) (ackWire : U32)
    (wire : LoopbackFinalAckWireFields bytes serverPort clientPort p2.synAckTx.cliAck32 ackWire)
    (ackEq : UInt32.ofNat ackWire.val = UInt32.ofNat p2.synAckTx.srvNext64.val) :
    ∃ server : LoopbackTcpRow,
      Tcp.take_predicted_state_ack vecTcpMemory host 0#usize bytes 0#u64 =
        ok (some (.Row 0#usize), { host with rows := loopbackTwoTcpRows server client }) ∧
      server.incarnation.state = .Established ∧
      server.incarnation.send.una = p2.synAckTx.srvNext64 ∧
      server.incarnation.send.max = p2.synAckTx.srvNext64 ∧
      server.incarnation.recv.next = p2.cliNext64 ∧
      server.reports.pending = false ∧ LoopbackFinalAckServerQuiet server :=
  bare_ip_loopback_tcp_predict_final_ack_quiet_in_table p2.finalAckPredecessor fields storage early
    keepAlive host client none rows bytes ackWire wire ackEq


/-- The native TCP state-prediction core consumes the exact final ACK on the
server slot of the reached pair, writes the established row, and preserves the
client slot. -/
theorem bare_ip_loopback_tcp_predict_final_ack
    (p2 : BareIpLoopbackPoll2SynAckOutcome hPortsNe p1)
    (fields : BareIpLoopbackServerSynAckFields p2.serverSynRcvd p2.synAckTx.serverAfter
      p2.synAckTx.srvNext64)
    (storage : BareIpLoopbackServerAckStorage p2.synAckTx.serverAfter)
    (early : p2.synAckTx.serverAfter.early.len = 0#usize)
    (keepAlive : p2.synAckTx.serverAfter.incarnation.last_keep_alive = seq.FAR)
    (host : AppVecTcpHost) (client : LoopbackTcpRow)
    (rows : host.rows = loopbackTwoTcpRows p2.synAckTx.serverAfter client)
    (bytes : Slice U8) (ackWire : U32)
    (wire : LoopbackFinalAckWireFields bytes serverPort clientPort p2.synAckTx.cliAck32 ackWire)
    (ackEq : UInt32.ofNat ackWire.val = UInt32.ofNat p2.synAckTx.srvNext64.val) :
    ∃ server : LoopbackTcpRow,
      Tcp.take_predicted_state_ack vecTcpMemory host 0#usize bytes 0#u64 =
        ok (some (.Row 0#usize), { host with rows := loopbackTwoTcpRows server client }) ∧
      server.incarnation.state = .Established ∧
      server.incarnation.send.una = p2.synAckTx.srvNext64 ∧
      server.incarnation.send.max = p2.synAckTx.srvNext64 ∧
      server.incarnation.recv.next = p2.cliNext64 ∧
      server.reports.pending = false := by
  obtain ⟨server, run, state, una, max, recv, noReport, _⟩ :=
    bare_ip_loopback_tcp_predict_final_ack_quiet p2 fields storage early keepAlive host client rows
      bytes ackWire wire ackEq
  exact ⟨server, run, state, una, max, recv, noReport⟩

#print axioms bare_ip_loopback_tcp_predict_final_ack_quiet
#print axioms bare_ip_loopback_tcp_predict_final_ack

end StackGlue.Poll

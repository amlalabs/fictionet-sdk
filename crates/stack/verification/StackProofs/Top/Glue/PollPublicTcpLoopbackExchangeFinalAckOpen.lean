import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeSynAckDecode
import TcpLayer.Lemmas.Close.Arrive.Ack.OfSynSpec
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Facts
import StackProofs.Top.Glue.PollPublicTcpLoopbackSendOpen

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
  {id : U32} {tcpKey udpKey : Array U8 32#usize}
  {f : BareIpLoopbackTcpPairFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
  {serverPort clientPort : U16} {hPortsNe : serverPort ≠ clientPort}
  {opened : BareIpLoopbackTcpOpenedState f serverPort clientPort}
  {p1 : BareIpLoopbackPoll1SynOutcome opened}

private theorem loopback_lift_wire (next : U64) (q : U32)
    (hLo : 4294967296 ≤ next.val) (hHi : next.val < 2 ^ 62)
    (hWire : seq.wire next = ok q) :
    seq.lift_seq next q = ok next := by
  obtain ⟨pos, hLift, _⟩ := Library.ok_of_spec (TcpLayerAcceptable.lift_seq_spec next q hHi)
  have hq : q.val = next.val % 2 ^ 32 := by
    rw [TcpEffect.wire_eq] at hWire
    rw [← Result.ok_injective hWire, UScalar.cast_val_eq]
    have hMask : (4294967295#u64 : U64).val = 2 ^ 32 - 1 := by decide
    rw [show (next &&& 4294967295#u64).val = next.val &&& (4294967295#u64).val from rfl,
      hMask, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_mod _ _
  have hPos : pos = next :=
    (TcpLayerTopCloseArriveTwClassify.lift_seq_eq_base_iff hLo hHi hLift).mpr (by
      rw [hq, ← UInt32.toNat_inj]
      simp)
  simpa only [hPos] using hLift

/-- Concrete server fields and wire sequence facts needed by final ACK
processing, independent of unused TCP arena capacity. -/
structure LoopbackFinalAckServerPredecessor (serverPort clientPort : U16) where
  serverBefore : LoopbackTcpRow
  serverAfter : LoopbackTcpRow
  cliIss32 : U32
  cliAck32 : U32
  cliIss64 : U64
  cliNext64 : U64
  cliIssVal : cliIss64.val = seq.CYCLE.val + cliIss32.val
  cliNextVal : cliNext64.val = cliIss64.val + 1
  cliAckWire : seq.wire cliNext64 = ok cliAck32
  srvIss32 : U32
  srvIss64 : U64
  srvNext64 : U64
  srvIssVal : srvIss64.val = seq.CYCLE.val + srvIss32.val
  srvNextVal : srvNext64.val = srvIss64.val + 1
  afterState : serverAfter.incarnation.state = .SynReceived
  afterEnds : serverAfter.incarnation.ends =
    { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address,
      local_port := serverPort, remote_port := clientPort }
  afterIss : serverAfter.incarnation.send.iss = srvIss64
  afterUna : serverAfter.incarnation.send.una = srvIss64
  afterMax : serverAfter.incarnation.send.max = srvNext64
  afterNext : serverAfter.incarnation.send.next = srvNext64
  afterRecvNext : serverAfter.incarnation.recv.next = cliNext64
  afterOwes : serverAfter.owes = false
  afterTwAtFar : serverAfter.incarnation.tw_at_far = false
  afterReportsPending : serverAfter.reports.pending = false
  afterReports : serverAfter.reports = conn.Reports.EMPTY
  afterWake : serverAfter.incarnation.timers.wake = 1000#u64
  beforeHot : serverBefore.incarnation.cold_mask.val &&& 19 = 0
  beforeColdTx : TcpLayerTopInv.coldTx serverBefore = false
  beforeColdRx : TcpLayerTopInv.coldRx serverBefore = false

def BareIpLoopbackPoll2SynAckOutcome.finalAckPredecessor
    (p2 : BareIpLoopbackPoll2SynAckOutcome hPortsNe p1) :
    LoopbackFinalAckServerPredecessor serverPort clientPort :=
  ⟨p2.serverSynRcvd, p2.synAckTx.serverAfter, p1.synTx.iss32, p2.synAckTx.cliAck32,
    p2.cliIss64, p2.cliNext64, p2.cliIssVal, p2.cliNextVal, p2.synAckTx.cliAckWire,
    p2.synAckTx.srvIss32, p2.synAckTx.srvIss64, p2.synAckTx.srvNext64,
    p2.synAckTx.srvIssVal, p2.synAckTx.srvNextVal, p2.synAckTx.afterState, p2.synAckTx.afterEnds,
    p2.synAckTx.afterIss, p2.synAckTx.afterUna, p2.synAckTx.afterMax, p2.synAckTx.afterNext,
    p2.synAckTx.afterRecvNext, p2.synAckTx.afterOwes, p2.synAckTx.afterTwAtFar,
    p2.synAckTx.afterReportsPending, p2.synAckTx.afterReports.trans p2.serverReports, p2.synAckTx.afterWake,
    p2.serverInputHot, p2.serverColdTx, p2.serverColdRx⟩

/-- A segment without SYN offers its window field as it stands when no Window Scale is agreed. -/
theorem loopback_offered_unscaled {row : LoopbackTcpRow} {seg : arrive.Seg}
    (noSyn : ((seg.flags &&& arrive.SYN) != 0#u8) = false)
    (shift : row.incarnation.agreed.send_shift = 0#u8) :
    (if ((seg.flags &&& arrive.SYN) != 0#u8) = true then ok (UScalar.cast .U64 seg.window)
      else UScalar.cast .U64 seg.window <<< row.incarnation.agreed.send_shift) =
      ok (core.convert.num.FromU64U16.from seg.window) := by
  simp only [noSyn, Bool.false_eq_true, ↓reduceIte, shift]
  let wnd := core.convert.num.FromU64U16.from seg.window
  obtain ⟨u, run, val⟩ := Library.ok_of_spec (U64.ShiftLeft_spec wnd 0#u8 (by decide))
  rwa [show u = wnd from UScalar.eq_of_val_eq (by simpa using val.1)] at run

/-- Open the exact server row emitted by the second poll using the sequence
numbers of the final ACK. The subsequent native ACK advancement reads this
row's unchanged SYN flight, Karn sample, and retransmit timer. -/
theorem bare_ip_loopback_tcp_server_ack_of_syn_with_storage_from_fields
    (pre : LoopbackFinalAckServerPredecessor serverPort clientPort)
    (fields : BareIpLoopbackServerSynAckFields pre.serverBefore pre.serverAfter
      pre.srvNext64)
    (offered : U64) :
    ∃ row : LoopbackTcpRow,
      arrive.Conn.ack_of_syn
        vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
        vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
        vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
        vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst
        pre.serverAfter pre.cliAck32 offered pre.srvNext64 = ok row ∧
      row.incarnation.state = .Established ∧
      row.incarnation.send.una = pre.srvIss64 ∧
      row.incarnation.send.max = pre.srvNext64 ∧
      row.incarnation.recv.next = pre.cliNext64 ∧
      row.incarnation.send.wl1 = pre.cliNext64 ∧
      row.incarnation.send.wl2 = pre.srvNext64 ∧
      (row.incarnation.send.window = offered ∧
        row.incarnation.send.taken = offered ∧
        (core.num.U64.saturating_add pre.srvNext64 offered).val ≤ row.incarnation.send.edge.val) ∧
      row.incarnation.karn = pre.serverAfter.incarnation.karn ∧
      row.incarnation.timers = pre.serverAfter.incarnation.timers ∧
      row.send_buffer = pre.serverAfter.send_buffer ∧
      row.flight = pre.serverAfter.flight ∧
      TcpLayerTopInv.ColdMaskSound row ∧
      row.incarnation.send.iss = pre.srvIss64 ∧
      row.incarnation.send.next = pre.srvNext64 ∧
      row.incarnation.send.fin = .None ∧
      row.reports = pre.serverAfter.reports ∧
      (BareIpLoopbackServerAckStorage pre.serverAfter → BareIpLoopbackServerAckStorage row) := by
  have hCycle : seq.CYCLE.val = 2 ^ 32 := by unfold seq.CYCLE; decide
  have hClientBound : pre.cliIss32.val < 2 ^ 32 := pre.cliIss32.hBounds
  have hPos : seq.lift_seq pre.serverAfter.incarnation.recv.next
      pre.cliAck32 = ok pre.cliNext64 := by
    rw [pre.afterRecvNext]
    exact loopback_lift_wire pre.cliNext64 pre.cliAck32
      (by rw [pre.cliNextVal, pre.cliIssVal, hCycle]; omega)
      (by rw [pre.cliNextVal, pre.cliIssVal, hCycle]; omega)
      pre.cliAckWire
  obtain ⟨_, _, _, _, hOpen, _, _, hCold⟩ :=
    TcpLayerTopCloseArriveAckOfSynSpec.ack_of_syn_syn_recv_spec
      vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
      vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
      vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
      vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst pre.serverAfter
      pre.cliAck32 offered pre.srvNext64 pre.cliNext64
      pre.afterState hPos
  refine ⟨_, hOpen, ?_, pre.afterUna, pre.afterMax, pre.afterRecvNext,
    rfl, rfl, ⟨rfl, rfl, loopback_offer_le_edge _ _⟩, rfl, rfl, rfl, rfl, hCold, pre.afterIss, pre.afterNext,
    fields.sendFin, rfl, ?_⟩
  · rw [fields.sendFin]
  · intro h
    exact ⟨h.ring, h.flight, h.sacked, h.congestion, h.rttConfig, h.rtt⟩
theorem bare_ip_loopback_tcp_server_ack_of_syn_with_storage
    (p2 : BareIpLoopbackPoll2SynAckOutcome hPortsNe p1)
    (fields : BareIpLoopbackServerSynAckFields p2.serverSynRcvd p2.synAckTx.serverAfter
      p2.synAckTx.srvNext64)
    (offered : U64) :
    ∃ row : LoopbackTcpRow,
      arrive.Conn.ack_of_syn
        vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
        vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
        vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
        vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst
        p2.synAckTx.serverAfter p2.synAckTx.cliAck32 offered p2.synAckTx.srvNext64 = ok row ∧
      row.incarnation.state = .Established ∧
      row.incarnation.send.una = p2.synAckTx.srvIss64 ∧
      row.incarnation.send.max = p2.synAckTx.srvNext64 ∧
      row.incarnation.recv.next = p2.cliNext64 ∧
      row.incarnation.send.wl1 = p2.cliNext64 ∧
      row.incarnation.send.wl2 = p2.synAckTx.srvNext64 ∧
      (row.incarnation.send.window = offered ∧
        row.incarnation.send.taken = offered ∧
        (core.num.U64.saturating_add p2.synAckTx.srvNext64 offered).val ≤ row.incarnation.send.edge.val) ∧
      row.incarnation.karn = p2.synAckTx.serverAfter.incarnation.karn ∧
      row.incarnation.timers = p2.synAckTx.serverAfter.incarnation.timers ∧
      row.send_buffer = p2.synAckTx.serverAfter.send_buffer ∧
      row.flight = p2.synAckTx.serverAfter.flight ∧
      TcpLayerTopInv.ColdMaskSound row ∧
      row.incarnation.send.iss = p2.synAckTx.srvIss64 ∧
      row.incarnation.send.next = p2.synAckTx.srvNext64 ∧
      row.incarnation.send.fin = .None ∧
      row.reports = p2.synAckTx.serverAfter.reports ∧
      (BareIpLoopbackServerAckStorage p2.synAckTx.serverAfter → BareIpLoopbackServerAckStorage row) :=
  bare_ip_loopback_tcp_server_ack_of_syn_with_storage_from_fields p2.finalAckPredecessor fields offered


/-- Open the exact server row emitted by the second poll using the sequence
numbers of the final ACK. The subsequent native ACK advancement uses this
row's unchanged SYN flight, Karn sample, and retransmit timer. -/
theorem bare_ip_loopback_tcp_server_ack_of_syn_from_fields
    (pre : LoopbackFinalAckServerPredecessor serverPort clientPort)
    (fields : BareIpLoopbackServerSynAckFields pre.serverBefore pre.serverAfter
      pre.srvNext64)
    (offered : U64) :
    ∃ row : LoopbackTcpRow,
      arrive.Conn.ack_of_syn
        vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
        vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
        vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
        vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst
        pre.serverAfter pre.cliAck32 offered pre.srvNext64 = ok row ∧
      row.incarnation.state = .Established ∧
      row.incarnation.send.una = pre.srvIss64 ∧
      row.incarnation.send.max = pre.srvNext64 ∧
      row.incarnation.recv.next = pre.cliNext64 ∧
      row.incarnation.send.wl1 = pre.cliNext64 ∧
      row.incarnation.send.wl2 = pre.srvNext64 ∧
      (row.incarnation.send.window = offered ∧
        row.incarnation.send.taken = offered ∧
        (core.num.U64.saturating_add pre.srvNext64 offered).val ≤ row.incarnation.send.edge.val) ∧
      row.incarnation.karn = pre.serverAfter.incarnation.karn ∧
      row.incarnation.timers = pre.serverAfter.incarnation.timers ∧
      row.send_buffer = pre.serverAfter.send_buffer ∧
      row.flight = pre.serverAfter.flight ∧
      TcpLayerTopInv.ColdMaskSound row := by
  obtain ⟨row, run, state, una, max, recv, wl1, wl2, win, karn, timers, send, flight, cold, _⟩ :=
    bare_ip_loopback_tcp_server_ack_of_syn_with_storage_from_fields pre fields offered
  exact ⟨row, run, state, una, max, recv, wl1, wl2, win, karn, timers, send, flight, cold⟩
theorem bare_ip_loopback_tcp_server_ack_of_syn
    (p2 : BareIpLoopbackPoll2SynAckOutcome hPortsNe p1)
    (fields : BareIpLoopbackServerSynAckFields p2.serverSynRcvd p2.synAckTx.serverAfter
      p2.synAckTx.srvNext64)
    (offered : U64) :
    ∃ row : LoopbackTcpRow,
      arrive.Conn.ack_of_syn
        vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
        vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
        vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
        vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst
        p2.synAckTx.serverAfter p2.synAckTx.cliAck32 offered p2.synAckTx.srvNext64 = ok row ∧
      row.incarnation.state = .Established ∧
      row.incarnation.send.una = p2.synAckTx.srvIss64 ∧
      row.incarnation.send.max = p2.synAckTx.srvNext64 ∧
      row.incarnation.recv.next = p2.cliNext64 ∧
      row.incarnation.send.wl1 = p2.cliNext64 ∧
      row.incarnation.send.wl2 = p2.synAckTx.srvNext64 ∧
      (row.incarnation.send.window = offered ∧
        row.incarnation.send.taken = offered ∧
        (core.num.U64.saturating_add p2.synAckTx.srvNext64 offered).val ≤ row.incarnation.send.edge.val) ∧
      row.incarnation.karn = p2.synAckTx.serverAfter.incarnation.karn ∧
      row.incarnation.timers = p2.synAckTx.serverAfter.incarnation.timers ∧
      row.send_buffer = p2.synAckTx.serverAfter.send_buffer ∧
      row.flight = p2.synAckTx.serverAfter.flight ∧
      TcpLayerTopInv.ColdMaskSound row := by
  obtain ⟨row, run, state, una, max, recv, wl1, wl2, win, karn, timers, send, flight, cold, _⟩ :=
    bare_ip_loopback_tcp_server_ack_of_syn_with_storage p2 fields offered
  exact ⟨row, run, state, una, max, recv, wl1, wl2, win, karn, timers, send, flight, cold⟩

/-- The native prediction tail opens the reached server on the decoded final
ACK using the receiver's next sequence and a full acknowledgment of its SYN. -/
theorem bare_ip_loopback_tcp_server_ack_opened_from_fields
    (pre : LoopbackFinalAckServerPredecessor serverPort clientPort)
    (fields : BareIpLoopbackServerSynAckFields pre.serverBefore pre.serverAfter
      pre.srvNext64)
    (seg : arrive.Seg)
    (noSyn : ((seg.flags &&& arrive.SYN) != 0#u8) = false)
    (seqEq : seg.seq = pre.cliAck32)
    (ackEq : UInt32.ofNat seg.ack.val = UInt32.ofNat pre.srvNext64.val) :
    seq.lift_seq pre.serverAfter.incarnation.send.una seg.ack = ok pre.srvNext64 ∧
    ∃ row : LoopbackTcpRow,
      TcpEffect.ArriveAckWithOpened
        vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
        vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
        vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
        vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst
        pre.serverAfter seg pre.srvNext64 row ∧
      row.incarnation.state = .Established ∧
      row.incarnation.send.una = pre.srvIss64 ∧
      row.incarnation.send.max = pre.srvNext64 ∧
      row.incarnation.recv.next = pre.cliNext64 ∧
      row.incarnation.karn = pre.serverAfter.incarnation.karn ∧
      row.incarnation.timers = pre.serverAfter.incarnation.timers ∧
      row.send_buffer = pre.serverAfter.send_buffer ∧
      row.flight = pre.serverAfter.flight ∧
      TcpLayerTopInv.ColdMaskSound row := by
  have hAckVal : seg.ack.val = (pre.srvIss32.val + 1) % 2 ^ 32 := by
    have hVal := congrArg UInt32.toNat ackEq
    rw [UInt32.toNat_ofNat_of_lt' (by exact seg.ack.hBounds), UInt32.toNat_ofNat',
      pre.srvNextVal, pre.srvIssVal] at hVal
    have hCycle : seq.CYCLE.val = 2 ^ 32 := by unfold seq.CYCLE; decide
    rwa [hCycle, Nat.add_assoc, Nat.add_mod_left] at hVal
  have hLift : seq.lift_seq pre.serverAfter.incarnation.send.una seg.ack =
      ok pre.srvNext64 := by
    rw [pre.afterUna]
    exact loopback_lift_seq_succ _ _ _ _ pre.srvIssVal hAckVal pre.srvNextVal
  have hDue : TcpEffect.AckOfSynDue pre.serverAfter pre.srvNext64 :=
    ⟨Or.inl pre.afterState, by rw [pre.afterUna, pre.srvNextVal]; omega⟩
  obtain ⟨row, hCall, hState, hUna, hMax, hRecv, _, _, _, hKarn, hTimers, hBuf, hFlight, hCold⟩ :=
    bare_ip_loopback_tcp_server_ack_of_syn_from_fields pre fields
      (core.convert.num.FromU64U16.from seg.window)
  rw [← seqEq] at hCall
  exact ⟨hLift, row, .ackOfSyn hDue (loopback_offered_unscaled noSyn fields.sendShift) hCall, hState, hUna, hMax, hRecv, hKarn, hTimers, hBuf,
    hFlight, hCold⟩

theorem bare_ip_loopback_tcp_server_ack_opened
    (p2 : BareIpLoopbackPoll2SynAckOutcome hPortsNe p1)
    (fields : BareIpLoopbackServerSynAckFields p2.serverSynRcvd p2.synAckTx.serverAfter
      p2.synAckTx.srvNext64)
    (seg : arrive.Seg)
    (noSyn : ((seg.flags &&& arrive.SYN) != 0#u8) = false)
    (seqEq : seg.seq = p2.synAckTx.cliAck32)
    (ackEq : UInt32.ofNat seg.ack.val = UInt32.ofNat p2.synAckTx.srvNext64.val) :
    seq.lift_seq p2.synAckTx.serverAfter.incarnation.send.una seg.ack = ok p2.synAckTx.srvNext64 ∧
    ∃ row : LoopbackTcpRow,
      TcpEffect.ArriveAckWithOpened
        vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
        vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
        vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
        vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst
        p2.synAckTx.serverAfter seg p2.synAckTx.srvNext64 row ∧
      row.incarnation.state = .Established ∧
      row.incarnation.send.una = p2.synAckTx.srvIss64 ∧
      row.incarnation.send.max = p2.synAckTx.srvNext64 ∧
      row.incarnation.recv.next = p2.cliNext64 ∧
      row.incarnation.karn = p2.synAckTx.serverAfter.incarnation.karn ∧
      row.incarnation.timers = p2.synAckTx.serverAfter.incarnation.timers ∧
      row.send_buffer = p2.synAckTx.serverAfter.send_buffer ∧
      row.flight = p2.synAckTx.serverAfter.flight ∧
      TcpLayerTopInv.ColdMaskSound row :=
  bare_ip_loopback_tcp_server_ack_opened_from_fields p2.finalAckPredecessor fields seg noSyn seqEq ackEq

#print axioms bare_ip_loopback_tcp_server_ack_opened
#print axioms bare_ip_loopback_tcp_server_ack_of_syn
#print axioms bare_ip_loopback_tcp_server_ack_of_syn_with_storage

end StackGlue.Poll

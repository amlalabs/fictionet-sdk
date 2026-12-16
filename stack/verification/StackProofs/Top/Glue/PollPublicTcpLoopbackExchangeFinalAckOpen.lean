import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeSynIngress
import TcpLayer.Lemmas.Close.Arrive.Ack.OfSynSpec
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Facts

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource}
  {id : U32} {tcpKey udpKey : Array U8 32#usize}
  {f : BareIpLoopbackTcpPairFixture sources ports loopbackZeroInstant id tcpKey udpKey}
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

/-- Open the exact server row emitted by the second poll using the sequence
numbers of the final ACK. The subsequent native ACK advancement uses this
row's unchanged SYN flight, Karn sample, and retransmit timer. -/
theorem bare_ip_loopback_tcp_server_ack_of_syn
    (p2 : BareIpLoopbackPoll2SynAckOutcome hPortsNe p1)
    (fields : BareIpLoopbackServerSynAckFields p2.serverSynRcvd p2.synAckTx.serverAfter
      p2.synAckTx.srvNext64)
    (window : U16) :
    ∃ row : LoopbackTcpRow,
      arrive.Conn.ack_of_syn
        vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
        vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
        vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
        vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst
        p2.synAckTx.serverAfter p2.synAckTx.cliAck32 window p2.synAckTx.srvNext64 = ok row ∧
      row.incarnation.state = .Established ∧
      row.incarnation.send.una = p2.synAckTx.srvIss64 ∧
      row.incarnation.send.max = p2.synAckTx.srvNext64 ∧
      row.incarnation.recv.next = p2.cliNext64 ∧
      row.incarnation.send.wl1 = p2.cliNext64 ∧
      row.incarnation.send.wl2 = p2.synAckTx.srvNext64 ∧
      row.incarnation.send.window = core.convert.num.FromU64U16.from window ∧
      row.incarnation.karn = p2.synAckTx.serverAfter.incarnation.karn ∧
      row.incarnation.timers = p2.synAckTx.serverAfter.incarnation.timers ∧
      row.send_buffer = p2.synAckTx.serverAfter.send_buffer ∧
      row.flight = p2.synAckTx.serverAfter.flight ∧
      TcpLayerTopInv.ColdMaskSound row := by
  have hCycle : seq.CYCLE.val = 2 ^ 32 := by unfold seq.CYCLE; decide
  have hClientBound : p1.synTx.iss32.val < 2 ^ 32 := p1.synTx.iss32.hBounds
  have hPos : seq.lift_seq p2.synAckTx.serverAfter.incarnation.recv.next
      p2.synAckTx.cliAck32 = ok p2.cliNext64 := by
    rw [p2.synAckTx.afterRecvNext]
    exact loopback_lift_wire p2.cliNext64 p2.synAckTx.cliAck32
      (by rw [p2.cliNextVal, p2.cliIssVal, hCycle]; omega)
      (by rw [p2.cliNextVal, p2.cliIssVal, hCycle]; omega)
      p2.synAckTx.cliAckWire
  let wnd := core.convert.num.FromU64U16.from window
  have hWnd : (wnd <<< p2.synAckTx.serverAfter.incarnation.agreed.send_shift) = ok wnd := by
    rw [fields.sendShift]
    obtain ⟨u, hShift, hVal⟩ := Library.ok_of_spec (U64.ShiftLeft_spec wnd 0#u8 (by decide))
    rwa [show u = wnd from UScalar.eq_of_val_eq (by simpa using hVal.1)] at hShift
  obtain ⟨_, _, _, _, hOpen, _, _, hCold⟩ :=
    TcpLayerTopCloseArriveAckOfSynSpec.ack_of_syn_syn_recv_spec
      vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
      vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
      vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
      vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst p2.synAckTx.serverAfter
      p2.synAckTx.cliAck32 window p2.synAckTx.srvNext64 wnd p2.cliNext64
      p2.synAckTx.afterState hPos hWnd
  refine ⟨_, hOpen, ?_, p2.synAckTx.afterUna, p2.synAckTx.afterMax, p2.synAckTx.afterRecvNext,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, hCold⟩
  rw [fields.sendFin]

#print axioms bare_ip_loopback_tcp_server_ack_of_syn

end StackGlue.Poll

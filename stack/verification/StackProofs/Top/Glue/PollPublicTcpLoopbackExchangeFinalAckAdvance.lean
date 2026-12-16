import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeFinalAckOpen
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaInnerTimerFrame

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_tcp TcpLayerTopInv
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

/-- The row whose ACK advances after the prediction path records the incoming
window field. Preserve the window maximum already installed by SYN opening. -/
def loopbackServerAckAdvanceInput (row : LoopbackTcpRow) (window : U16) : LoopbackTcpRow :=
  { row with
    incarnation.has_rx_ack_window := true
    incarnation.last_rx_ack_window := window
    incarnation.send := { row.incarnation.send with
      max_window := if core.convert.num.FromU64U16.from window > row.incarnation.send.max_window
        then core.convert.num.FromU64U16.from window else row.incarnation.send.max_window } }

/-- Advance the native server's SND.UNA from ISS through the SYN. Its one
acknowledged sequence number belongs to the SYN and consumes zero send bytes. -/
theorem loopback_server_advance_final_ack_with_window
    (row : LoopbackTcpRow) (window : U16) (ack : U64)
    (state : row.incarnation.state = .Established)
    (fin : row.incarnation.send.fin = .None)
    (una : row.incarnation.send.una = row.incarnation.send.iss)
    (top : row.incarnation.send.max = ack)
    (succ : ack.val = row.incarnation.send.iss.val + 1)
    (cycle : seq.CYCLE.val ≤ row.incarnation.send.iss.val)
    (limit : ack.val ≤ seq.LIMIT.val)
    (cold : ColdMaskSound row) (storage : BareIpLoopbackServerAckStorage row) :
    ∃ advanced : LoopbackTcpRow,
      arrive.Conn.advance_una bRef bMut eRef eMut (loopbackServerAckAdvanceInput row window) ack none =
        ok advanced ∧
      advanced.incarnation.state = .Established ∧
      advanced.incarnation.send.una = ack ∧
      advanced.incarnation.send.max = ack ∧
      advanced.incarnation.recv = row.incarnation.recv ∧
      advanced.send_buffer.len.val = row.send_buffer.len.val ∧
      advanced.incarnation.send.wl1 = row.incarnation.send.wl1 ∧
      advanced.incarnation.send.wl2 = row.incarnation.send.wl2 ∧
      advanced.incarnation.send.window = row.incarnation.send.window ∧
      advanced.incarnation.send.iss = row.incarnation.send.iss ∧
      advanced.incarnation.send.fin = .None ∧
      advanced.reports = row.reports := by
  let before : LoopbackTcpRow := { loopbackServerAckAdvanceInput row window with recovery_exit := none }
  have issHi : row.incarnation.send.iss.val < seq.LIMIT.val := by omega
  have unaGe : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := by rw [una]
  have unaLt : row.incarnation.send.una.val < ack.val := by rw [una, succ]; omega
  have room : min ack.val
      (match before.incarnation.send.fin with
        | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
      max before.incarnation.send.una.val (before.incarnation.send.iss.val + 1) = 0 := by
    change min ack.val
      (match row.incarnation.send.fin with
        | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
      max row.incarnation.send.una.val (row.incarnation.send.iss.val + 1) = 0
    rw [fin, succ, una]
    omega
  have hAckLe : ack.val ≤ before.incarnation.send.max.val := by
    change ack.val ≤ row.incarnation.send.max.val
    rw [top]
  have hMaxLimit : before.incarnation.send.max.val ≤ seq.LIMIT.val := by
    change row.incarnation.send.max.val ≤ seq.LIMIT.val
    rwa [top]
  have hRoom :
      min ack.val (match before.incarnation.send.fin with
        | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
      max before.incarnation.send.una.val (before.incarnation.send.iss.val + 1) <
        2 ^ UScalarTy.Usize.numBits := by
    exact (congrArg (fun n : Nat => n < 2 ^ UScalarTy.Usize.numBits) room).mpr (Nat.two_pow_pos _)
  obtain ⟨advanced, run, sameState, post⟩ :=
    TcpLayerTopCloseArriveUnaSpec.advance_una_inner_total_spec bRef bMut eRef eMut
      (bufLaw vecTcpStorageLaws) (runsLaw vecTcpStorageLaws) before ack none false
      cold storage.ring storage.flight storage.sacked cycle issHi unaGe unaLt hAckLe hMaxLimit
      storage.congestion storage.rttConfig storage.rtt hRoom
  rcases post with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hIss,
    hUna, _, hMax, hWindow, hWl1, hWl2, _, hFin, _, _, hLen, _, hRecv, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, hReports, _⟩
  have hLength : advanced.send_buffer.len.val = row.send_buffer.len.val := by
    exact (congrArg (fun n : Nat => advanced.send_buffer.len.val = before.send_buffer.len.val - n)
      room).mp hLen
  refine ⟨advanced, ?_, sameState.trans state, hUna, hMax.trans top, hRecv, hLength,
    hWl1, hWl2, hWindow, hIss, hFin.trans fin, hReports⟩
  rw [TcpEffect.advance_una_eq]
  exact run

/-- Advance the native server's SND.UNA from ISS through the SYN. Its one
acknowledged sequence number belongs to the SYN and consumes zero send bytes. -/
theorem loopback_server_advance_final_ack
    (row : LoopbackTcpRow) (window : U16) (ack : U64)
    (state : row.incarnation.state = .Established)
    (fin : row.incarnation.send.fin = .None)
    (una : row.incarnation.send.una = row.incarnation.send.iss)
    (top : row.incarnation.send.max = ack)
    (succ : ack.val = row.incarnation.send.iss.val + 1)
    (cycle : seq.CYCLE.val ≤ row.incarnation.send.iss.val)
    (limit : ack.val ≤ seq.LIMIT.val)
    (cold : ColdMaskSound row) (storage : BareIpLoopbackServerAckStorage row) :
    ∃ advanced : LoopbackTcpRow,
      arrive.Conn.advance_una bRef bMut eRef eMut (loopbackServerAckAdvanceInput row window) ack none =
        ok advanced ∧
      advanced.incarnation.state = .Established ∧
      advanced.incarnation.send.una = ack ∧
      advanced.incarnation.send.max = ack ∧
      advanced.incarnation.recv = row.incarnation.recv ∧
      advanced.send_buffer.len.val = row.send_buffer.len.val := by
  obtain ⟨advanced, run, established, advancedUna, advancedMax, recv, length, _⟩ :=
    loopback_server_advance_final_ack_with_window row window ack state fin una top succ cycle limit cold storage
  exact ⟨advanced, run, established, advancedUna, advancedMax, recv, length⟩

#print axioms loopback_server_advance_final_ack_with_window
#print axioms loopback_server_advance_final_ack

end StackGlue.Poll

import TcpLayer.Lemmas.Timers.Row.Emit.SentTotalAndCore

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopTimersBurstHost (PreparedRowReady)

set_option autoImplicit false

namespace TcpLayerTopTimersRowUnsent

variable {M Bf Rn Rw Ow : Type}

/-- `output.Conn.sent` always succeeds on a `PreparedRowReady` row satisfying
`RowsInv.slot_wf` bounds and a well-formed flight table (`sent` writes it). -/
theorem sent_total_of_built {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {row : conn.Conn Bf Rn} {b : output.Built} {len : Usize}
    (now : U64)
    (hready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row b len)
    (_hft : HasFourTuple row.state)
    (hcold : ColdMaskSound row)
    (hsack : TcpLayerSackInv.SackBoardInv (runsLaw laws) row)
    (htxt : TcpLayerSegmentFin.PlanTextSpan row b.plan)
    (hmss : row.incarnation.congestion.mss.val ≤ 65535)
    (hspan : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826)
    (hrsh : row.agreed.receive_shift.val ≤ 14)
    (hedge_lt : row.recv.edge.val < seq.LIMIT.val - 1)
    (hnxt_le : row.recv.next.val ≤ row.recv.edge.val)
    (hflight : RowFlightWf (runsLaw laws) row)
    (hsend_end : textStart row + row.send_buffer.len.val < seq.LIMIT.val)
    (hiss_min : seq.CYCLE.val ≤ row.incarnation.send.iss.val) :
    ∃ after, output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row b now = ok after := by
  obtain ⟨after, sent, _⟩ := TcpLayerTopTimersRowEmit.sent_total_and_core
    _ _ _ _ (runsLaw laws) row b len now hready hcold hsack hspan htxt hrsh hedge_lt hnxt_le hmss
    hflight hsend_end hiss_min
  exact ⟨after, sent⟩

#print axioms sent_total_of_built

end TcpLayerTopTimersRowUnsent

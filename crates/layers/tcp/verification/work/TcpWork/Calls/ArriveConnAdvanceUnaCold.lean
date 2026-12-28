import TcpWork.Explore.Tactic
import TcpWork.Keeps.ArriveConnAdvanceUnaCold
import FictionetLayerTcpCounted.congestion_icbrt_loop
import TcpWork.Keeps.ConnConnClearLimitedTransmit
import TcpWork.Calls.AssembleRunsPruneBelow
import TcpWork.Keeps.AssembleRunsPruneBelow
import TcpWork.Calls.ArriveConnSampleFromAck
import TcpWork.Keeps.ArriveConnSampleFromAck
import TcpWork.Keeps.ArriveConnEpRoundAck
import TcpWork.Calls.ArriveConnRecoveryAcked
import TcpWork.Keeps.ArriveConnRecoveryAcked
import TcpWork.Calls.ArriveConnAdvanceUnaCubic
import TcpWork.Keeps.ArriveConnAdvanceUnaCubic
import TcpWork.Keeps.ArriveConnFinishFastRecovery
import TcpWork.Keeps.ConnConnRefreshColdMask
import FictionetLayerTcpCounted.arrive_Conn_advance_una_cold

/-! # Work of `arrive.Conn.advance_una_cold`

Its steps and callbacks, and the bound of each call it makes at the sizes
`NE`, `NS`, `NF` of the row's early runs, scoreboard and flight table and
`L` of the segment (`explore_def`); the walk (`explore_work`) proves it. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

explore_def arrive.Conn.advance_una_cold

theorem arrive.Conn.advance_una_cold.work {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (una : Std.U64) (ack : Std.U64)
  (acked : Std.U64) (stamps : Option (Std.U32 × Std.U32)) (ece_block : Bool)
    (NE NS NF L : Nat) (hS : self.sacked.len.val + 0 ≤ NS)
    (hF : self.flight.len.val + 0 ≤ NF) :
    Bounded (arrive.Conn.advance_una_cold coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self una ack acked stamps ece_block) (arrive.Conn.advance_una_cold.K NE NS NF L) := by
  apply Counted.Bounded.of_run
  intro out c h
  have _params : Params NE NS NF L := trivial
  have _base : Base self := trivial
  explore_work h

end fictionet_layer_tcp.Counted

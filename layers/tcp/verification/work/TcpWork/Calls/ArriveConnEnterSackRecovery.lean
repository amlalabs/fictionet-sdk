import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.arrive_Conn_enter_sack_recovery
import TcpWork.Calls.AssembleRunsLostEdge
import TcpWork.Keeps.ArriveConnCapSuccessiveLoss
import TcpWork.Keeps.ConnConnClearLimitedTransmit
import TcpWork.Keeps.ArriveConnInitRecoveryBudget
import TcpWork.Keeps.ConnConnRefreshColdMask

/-! # Work of `arrive.Conn.enter_sack_recovery`

Its steps and callbacks, and the bound of each call it makes at the sizes
`NE`, `NS`, `NF` of the row's early runs, scoreboard and flight table and
`L` of the segment (`explore_def`); the walk (`explore_work`) proves it. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

explore_def arrive.Conn.enter_sack_recovery

theorem arrive.Conn.enter_sack_recovery.work {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (ece_block : Bool)
  (advancing_ack : Bool)
    (NE NS NF L : Nat) (hE : self.early.len.val + 0 ≤ NE)
    (hS : self.sacked.len.val + 0 ≤ NS)
    (hF : self.flight.len.val + 0 ≤ NF) :
    Bounded (arrive.Conn.enter_sack_recovery coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self ece_block advancing_ack) (arrive.Conn.enter_sack_recovery.K NE NS NF L) := by
  apply Counted.Bounded.of_run
  intro out c h
  have _params : Params NE NS NF L := trivial
  have _base : Base self := trivial
  unfold arrive.Conn.enter_sack_recovery.K
  unfold arrive.Conn.enter_sack_recovery at h
  explore_work h

end fictionet_layer_tcp.Counted

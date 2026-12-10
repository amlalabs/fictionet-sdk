import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.arrive_Conn_ep_round_check
import TcpWork.Keeps.ArriveConnEpRoundCheck
import TcpWork.Calls.ArriveConnSackRecovery
import TcpWork.Keeps.ArriveConnSackRecovery
import TcpWork.Keeps.ConnConnEndLimitedCredit
import TcpWork.Keeps.ConnConnClearLimitedTransmit
import TcpWork.Keeps.ArriveConnInitRecoveryBudget
import TcpWork.Keeps.ArriveConnCapSuccessiveLoss
import TcpWork.Keeps.ConnConnRefreshColdMask

/-! # Work of `arrive.Conn.duplicate`

Its steps and callbacks, and the bound of each call it makes at the sizes
`NE`, `NS`, `NF` of the row's early runs, scoreboard and flight table and
`L` of the segment (`explore_def`); the walk (`explore_work`) proves it. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

explore_def arrive.Conn.duplicate

theorem arrive.Conn.duplicate.work {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (window : Std.U16) (ece_block : Bool)
  (new_sack : Bool)
    (NE NS NF L : Nat) (hE : self.early.len.val + 0 ≤ NE)
    (hS : self.sacked.len.val + 0 ≤ NS)
    (hF : self.flight.len.val + 0 ≤ NF) :
    Bounded (arrive.Conn.duplicate coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self window ece_block new_sack) (arrive.Conn.duplicate.K NE NS NF L) := by
  apply Counted.Bounded.of_run
  intro out c h
  have _params : Params NE NS NF L := trivial
  have _base : Base self := trivial
  unfold arrive.Conn.duplicate.K
  unfold arrive.Conn.duplicate at h
  explore_work h

end fictionet_layer_tcp.Counted

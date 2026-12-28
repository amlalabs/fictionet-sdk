import TcpWork.Explore.Tactic
import TcpWork.Calls.ArriveConnSampleFromAck
import FictionetLayerTcpCounted.arrive_Conn_observe_rtt
import TcpWork.Keeps.ArriveConnSampleFromAck
import TcpWork.Keeps.ConnConnRefreshColdMask
import TcpWork.Keeps.ConnConnSetRetransmit
import TcpWork.Keeps.AliveConnArmIdle
import FictionetLayerTcpCounted.arrive_Conn_syn_acked

/-! # Work of `arrive.Conn.syn_acked`

Its steps and callbacks, and the bound of each call it makes at the sizes
`NE`, `NS`, `NF` of the row's early runs, scoreboard and flight table and
`L` of the segment (`explore_def`); the walk (`explore_work`) proves it. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

explore_def arrive.Conn.syn_acked

theorem arrive.Conn.syn_acked.work {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (seg : arrive.Seg)
    (NE NS NF L : Nat) (hF : self.flight.len.val + 0 ≤ NF) :
    Bounded (arrive.Conn.syn_acked coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg) (arrive.Conn.syn_acked.K NE NS NF L) := by
  apply Counted.Bounded.of_run
  intro out c h
  have _params : Params NE NS NF L := trivial
  have _base : Base self := trivial
  explore_work h

end fictionet_layer_tcp.Counted

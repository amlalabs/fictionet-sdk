import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.arrive_Conn_advance_una
import TcpWork.Keeps.ArriveConnUpdateWindow
import TcpWork.Calls.RingRingWrite
import TcpWork.Keeps.ArriveConnTextTaken
import TcpWork.Keeps.ArriveConnReset
import TcpWork.Calls.ArriveConnArriveOpenGeneral
import TcpWork.Calls.ArriveConnAdvanceUna
import TcpWork.Keeps.ArriveConnAdvanceUna
import TcpWork.Keeps.ArriveConnTakeWindow
import TcpWork.Keeps.OutputConnStartWait
import FictionetLayerTcpCounted.arrive_Conn_arrive_open

/-! # Work of `arrive.Conn.arrive_open`

Its steps and callbacks, and the bound of each call it makes at the sizes
`NE`, `NS`, `NF` of the row's early runs, scoreboard and flight table and
`L` of the segment (`explore_def`); the walk (`explore_work`) proves it. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

explore_def arrive.Conn.arrive_open

theorem arrive.Conn.arrive_open.work {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (seg : arrive.Seg)
  (bytes : Slice Std.U8)
    (NE NS NF L : Nat) (hE : self.early.len.val + 1 ≤ NE)
    (hS : self.sacked.len.val + 4 ≤ NS)
    (hF : self.flight.len.val + 0 ≤ NF)
    (h_bytes : bytes.length ≤ L) :
    Bounded (arrive.Conn.arrive_open coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg bytes) (arrive.Conn.arrive_open.K NE NS NF L) := by
  apply Counted.Bounded.of_run
  intro out c h
  have _params : Params NE NS NF L := trivial
  have _base : Base self := trivial
  explore_work h

end fictionet_layer_tcp.Counted

import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.arrive_Conn_advance_una
import TcpWork.Calls.ArriveConnAdvanceUnaInner
import TcpWork.Keeps.ArriveConnAdvanceUnaInner

/-! # Work of `arrive.Conn.advance_una`

Its steps and callbacks, and the bound of each call it makes at the sizes
`NE`, `NS`, `NF` of the row's early runs, scoreboard and flight table and
`L` of the segment (`explore_def`); the walk (`explore_work`) proves it. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

explore_def arrive.Conn.advance_una

theorem arrive.Conn.advance_una.work {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (ack : Std.U64)
  (stamps : Option (Std.U32 × Std.U32))
    (NE NS NF L : Nat) (hE : self.early.len.val + 0 ≤ NE)
    (hS : self.sacked.len.val + 0 ≤ NS)
    (hF : self.flight.len.val + 0 ≤ NF) :
    Bounded (arrive.Conn.advance_una coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self ack stamps) (arrive.Conn.advance_una.K NE NS NF L) := by
  apply Counted.Bounded.of_run
  intro out c h
  have _params : Params NE NS NF L := trivial
  have _base : Base self := trivial
  unfold arrive.Conn.advance_una.K
  unfold arrive.Conn.advance_una at h
  explore_work h

end fictionet_layer_tcp.Counted

import TcpWork.Explore.Tactic
import TcpWork.Calls.ArriveConnSampleOwnClock
import FictionetLayerTcpCounted.arrive_Conn_observe_rtt
import TcpWork.Keeps.ArriveConnSampleOwnClock
import TcpWork.Keeps.ArriveConnSample
import FictionetLayerTcpCounted.arrive_Conn_sample_from_ack

/-! # Work of `arrive.Conn.sample_from_ack`

Its steps and callbacks, and the bound of each call it makes at the sizes
`NE`, `NS`, `NF` of the row's early runs, scoreboard and flight table and
`L` of the segment (`explore_def`); the walk (`explore_work`) proves it. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

explore_def arrive.Conn.sample_from_ack

theorem arrive.Conn.sample_from_ack.work {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E)
  (stamps : Option (Std.U32 × Std.U32)) (una ack : Std.U64)
    (NE NS NF L : Nat) (hF : self.flight.len.val + 0 ≤ NF) :
    Bounded (arrive.Conn.sample_from_ack coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self stamps una ack) (arrive.Conn.sample_from_ack.K NE NS NF L) := by
  apply Counted.Bounded.of_run
  intro out c h
  have _params : Params NE NS NF L := trivial
  have _base : Base self := trivial
  explore_work h

end fictionet_layer_tcp.Counted

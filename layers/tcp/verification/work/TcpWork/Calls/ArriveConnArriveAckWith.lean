import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.assemble_Runs_add
import TcpWork.Keeps.ConnConnInvalidAckPaced
import TcpWork.Keeps.ArriveConnAckOfSyn
import TcpWork.Calls.ArriveConnAcceptAck
import TcpWork.Keeps.ArriveConnAcceptAck

/-! # Work of `arrive.Conn.arrive_ack_with`

Its steps and callbacks, and the bound of each call it makes at the sizes
`NE`, `NS`, `NF` of the row's early runs, scoreboard and flight table and
`L` of the segment (`explore_def`); the walk (`explore_work`) proves it. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

explore_def arrive.Conn.arrive_ack_with

theorem arrive.Conn.arrive_ack_with.work {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (seg : arrive.Seg)
  (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize)
  (sack_len : Std.U8)
    (NE NS NF L : Nat) (hE : self.early.len.val + 0 ≤ NE)
    (hS : self.sacked.len.val + 4 ≤ NS)
    (hF : self.flight.len.val + 0 ≤ NF) :
    Bounded (arrive.Conn.arrive_ack_with coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg sack sack_len) (arrive.Conn.arrive_ack_with.K NE NS NF L) := by
  apply Counted.Bounded.of_run
  intro out c h
  have _params : Params NE NS NF L := trivial
  have _base : Base self := trivial
  unfold arrive.Conn.arrive_ack_with.K
  unfold arrive.Conn.arrive_ack_with at h
  explore_work h

end fictionet_layer_tcp.Counted

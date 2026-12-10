import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.arrive_Conn_advance_una
import TcpWork.Calls.ArriveConnArriveOpenGeneralWith
import TcpWork.Calls.ArriveConnArriveOpen
import TcpWork.Calls.ArriveConnArriveOpenGeneral
import TcpWork.Keeps.ArriveConnCrossingSynAck

/-! # Work of `arrive.Conn.arrive_open_with`

Its steps and callbacks, and the bound of each call it makes at the sizes
`NE`, `NS`, `NF` of the row's early runs, scoreboard and flight table and
`L` of the segment (`explore_def`); the walk (`explore_work`) proves it. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

explore_def arrive.Conn.arrive_open_with

theorem arrive.Conn.arrive_open_with.work {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E)
  (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg)
  (bytes : Slice Std.U8) (ce : Bool) (tw_offers : Bool)
    (NE NS NF L : Nat) (hE : self.early.len.val + 1 ≤ NE)
    (hS : self.sacked.len.val + 4 ≤ NS)
    (hF : self.flight.len.val + 0 ≤ NF)
    (h_bytes : bytes.length ≤ L) :
    Bounded (arrive.Conn.arrive_open_with coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self decoded seg bytes ce tw_offers) (arrive.Conn.arrive_open_with.K NE NS NF L) := by
  apply Counted.Bounded.of_run
  intro out c h
  have _params : Params NE NS NF L := trivial
  have _base : Base self := trivial
  unfold arrive.Conn.arrive_open_with.K
  unfold arrive.Conn.arrive_open_with at h
  explore_work h

end fictionet_layer_tcp.Counted

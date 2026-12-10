import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.arrive_Conn_paws_rejects_fields
import TcpWork.Keeps.ArriveConnArriveReset
import TcpWork.Keeps.ArriveConnRetryPassiveSyn
import TcpWork.Keeps.ConnConnInvalidAckPaced
import TcpWork.Keeps.ArriveConnCrossingSynAckArrived
import TcpWork.Keeps.ArriveConnTimeWaitAgain
import TcpWork.Keeps.ArriveConnArriveOpenSyn
import TcpWork.Keeps.ArriveConnAckBeforeSynAck
import TcpWork.Calls.ArriveConnArriveAckWith
import TcpWork.Keeps.ArriveConnArriveAckWith
import TcpWork.Keeps.AliveConnHeard
import TcpWork.Keeps.ArriveConnNoteTimestamp
import TcpWork.Keeps.ConnConnRefreshColdMask
import TcpWork.Calls.ArriveConnArriveText

/-! # Work of `arrive.Conn.arrive_open_general_with`

Its steps and callbacks, and the bound of each call it makes at the sizes
`NE`, `NS`, `NF` of the row's early runs, scoreboard and flight table and
`L` of the segment (`explore_def`); the walk (`explore_work`) proves it. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

explore_def arrive.Conn.arrive_open_general_with

set_option profiler true in
set_option profiler.threshold 200 in
theorem arrive.Conn.arrive_open_general_with.work_prof {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (seg : arrive.Seg)
  (bytes : Slice Std.U8)
  (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize)
  (sack_len : Std.U8) (ce : Bool)
    (NE NS NF L : Nat) (hE : self.early.len.val + 1 ≤ NE)
    (hS : self.sacked.len.val + 4 ≤ NS)
    (hF : self.flight.len.val + 0 ≤ NF)
    (h_bytes : bytes.length ≤ L) :
    Bounded (arrive.Conn.arrive_open_general_with coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg bytes sack sack_len ce) (arrive.Conn.arrive_open_general_with.K NE NS NF L) := by
  apply Counted.Bounded.of_run
  intro out c h
  have _params : Params NE NS NF L := trivial
  have _base : Base self := trivial
  unfold arrive.Conn.arrive_open_general_with.K
  unfold arrive.Conn.arrive_open_general_with at h
  explore_work h

end fictionet_layer_tcp.Counted

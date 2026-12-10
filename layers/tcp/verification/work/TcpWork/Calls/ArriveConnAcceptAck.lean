import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.assemble_Runs_add
import TcpWork.Calls.ArriveConnIngestSackBlocks
import TcpWork.Keeps.ArriveConnIngestSackBlocks
import TcpWork.Keeps.ArriveConnHandleEce
import TcpWork.Calls.ArriveConnAdvanceUnaInner
import TcpWork.Keeps.ArriveConnAdvanceUnaInner
import TcpWork.Calls.ArriveConnDuplicate
import TcpWork.Keeps.ArriveConnDuplicate
import TcpWork.Calls.ArriveConnEnterSackRecovery
import TcpWork.Keeps.ArriveConnEnterSackRecovery
import TcpWork.Keeps.ArriveConnTakeWindow
import TcpWork.Keeps.AliveConnZwpAcked
import TcpWork.Keeps.AliveConnArmIdle
import TcpWork.Keeps.ArriveConnAfterAck

/-! # Work of `arrive.Conn.accept_ack`

Its steps and callbacks, and the bound of each call it makes at the sizes
`NE`, `NS`, `NF` of the row's early runs, scoreboard and flight table and
`L` of the segment (`explore_def`); the walk (`explore_work`) proves it. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

explore_def arrive.Conn.accept_ack

theorem arrive.Conn.accept_ack.work {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (seg : arrive.Seg)
  (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize)
  (sack_len : Std.U8) (ack : Std.U64)
    (NE NS NF L : Nat) (hE : self.early.len.val + 0 ≤ NE)
    (hS : self.sacked.len.val + 4 ≤ NS)
    (hF : self.flight.len.val + 0 ≤ NF) :
    Bounded (arrive.Conn.accept_ack coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg sack sack_len ack) (arrive.Conn.accept_ack.K NE NS NF L) := by
  apply Counted.Bounded.of_run
  intro out c h
  have _params : Params NE NS NF L := trivial
  have _base : Base self := trivial
  unfold arrive.Conn.accept_ack.K
  unfold arrive.Conn.accept_ack at h
  explore_work h

end fictionet_layer_tcp.Counted

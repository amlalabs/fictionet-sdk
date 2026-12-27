import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.seat_syn_iss
import TcpWork.Keeps.OutputConnStartWait
import TcpWork.Keeps.OutputConnTick
import TcpWork.Calls.Listen
import TcpWork.Calls.ListenWithMtu
import TcpWork.Calls.SeatSynIss
import TcpWork.Keeps.SeatSynIss
import TcpWork.Calls.ArriveConnArriveSynSent
import TcpWork.Calls.ArriveConnArriveOpenWith
import FictionetLayerTcpCounted.arrive_row_with_mtu

/-! # Work of `arrive_row_with_mtu`

Its steps and callbacks, and the bound of each call it makes at the sizes
`NE`, `NS`, `NF` of the row's early runs, scoreboard and flight table and
`L` of the segment (`explore_def`); the walk (`explore_work`) proves it. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

explore_def arrive_row_with_mtu

theorem arrive_row_with_mtu.work {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (row : conn.Conn B E) (key : Array Std.U8 32#usize) {micros : Std.U64}
  (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg)
  (bytes : Slice Std.U8) (network : fictionet_proto_tcp.segment.Network)
  (source_port : Std.U16) (destination_port : Std.U16) (ce : Bool)
  (tw_offers : Bool) (now : Std.U64) (mtu : Std.U32)
    (NE NS NF L : Nat) (hE : row.early.len.val + 1 ≤ NE)
    (hS : row.sacked.len.val + 4 ≤ NS)
    (hF : row.flight.len.val + 0 ≤ NF)
    (h_bytes : bytes.length ≤ L) :
    Bounded (arrive_row_with_mtu coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst row key micros decoded seg bytes network source_port destination_port ce tw_offers now mtu) (arrive_row_with_mtu.K NE NS NF L) := by
  apply Counted.Bounded.of_run
  intro out c h
  have _params : Params NE NS NF L := trivial
  have _base : Base row := trivial
  explore_work h

end fictionet_layer_tcp.Counted

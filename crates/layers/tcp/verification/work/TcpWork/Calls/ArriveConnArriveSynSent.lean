import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.arrive_Conn_echoes_unsent
import TcpWork.Keeps.ArriveConnReset
import TcpWork.Keeps.AliveConnHeard
import TcpWork.Keeps.ArriveConnAgree
import TcpWork.Keeps.ConnConnRefreshColdMask
import TcpWork.Calls.ArriveConnSynAcked
import TcpWork.Keeps.ArriveConnSynAcked
import TcpWork.Keeps.OutputConnStartWait
import TcpWork.Keeps.ArriveConnOfferWindow
import TcpWork.Keeps.ArriveConnOfferSynWindow
import TcpWork.Calls.ArriveConnArriveText
import FictionetLayerTcpCounted.arrive_Conn_arrive_syn_sent

/-! # Work of `arrive.Conn.arrive_syn_sent`

Its steps and callbacks, and the bound of each call it makes at the sizes
`NE`, `NS`, `NF` of the row's early runs, scoreboard and flight table and
`L` of the segment (`explore_def`); the walk (`explore_work`) proves it. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

explore_def arrive.Conn.arrive_syn_sent

theorem arrive.Conn.arrive_syn_sent.work {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (mss : Option Std.U16)
  (window_scale : Option Std.U8)
  (sack_permitted : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg)
  (bytes : Slice Std.U8) (shift : Std.U8)
    (NE NS NF L : Nat) (hE : self.early.len.val + 1 ≤ NE)
    (hF : self.flight.len.val + 0 ≤ NF)
    (h_bytes : bytes.length ≤ L) :
    Bounded (arrive.Conn.arrive_syn_sent coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self mss window_scale sack_permitted seg bytes shift) (arrive.Conn.arrive_syn_sent.K NE NS NF L) := by
  apply Counted.Bounded.of_run
  intro out c h
  have _params : Params NE NS NF L := trivial
  have _base : Base self := trivial
  explore_work h

end fictionet_layer_tcp.Counted

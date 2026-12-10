import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.output_shift_for_loop
import TcpWork.Calls.UserConnStartSending
import TcpWork.Calls.OutputShiftFor
import TcpWork.Keeps.ArriveConnAgree
import TcpWork.Keeps.ConnConnRefreshColdMask
import TcpWork.Keeps.ArriveConnOfferSynWindow

/-! # Work of `user.Conn.accept_syn_with_mtu`

Its steps and callbacks, and the bound of each call it makes at the sizes
`NE`, `NS`, `NF` of the row's early runs, scoreboard and flight table and
`L` of the segment (`explore_def`); the walk (`explore_work`) proves it. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

explore_def user.Conn.accept_syn_with_mtu

theorem user.Conn.accept_syn_with_mtu.work {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (mss : Option Std.U16)
  (window_scale : Option Std.U8)
  (sack_permitted : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg)
  (ends : conn.Ends) (now : Std.U64) (mtu : Std.U32)
    (NE NS NF L : Nat) (hE : self.early.len.val + 0 ≤ NE)
    (hS : self.sacked.len.val + 0 ≤ NS) (hF : self.flight.len.val + 0 ≤ NF) :
    Bounded (user.Conn.accept_syn_with_mtu coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self mss window_scale sack_permitted seg ends now mtu) (user.Conn.accept_syn_with_mtu.K NE NS NF L) := by
  apply Counted.Bounded.of_run
  intro out c h
  have _params : Params NE NS NF L := trivial
  have _base : Base self := trivial
  unfold user.Conn.accept_syn_with_mtu.K
  unfold user.Conn.accept_syn_with_mtu at h
  explore_work h

end fictionet_layer_tcp.Counted

import TcpLayer.Lemmas.Frame.Outer.Run
import TcpLayer.Lemmas.Frame.Outer.UserConnAcceptSynWithMtu

/-! # `user.Conn.accept_syn` keeps the row's bound address and listener port

A successful run of `user.Conn.accept_syn` leaves the row's `bound` and `listener_port` as they
were: only OPEN, the SYN-cookie seat and `reset_closed_in_place` write them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerOuter

theorem user_Conn_accept_syn_out
    {B : Type}
    {E : Type}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8))
    (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8))
    (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run))
    (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E)
    (mss : Option Std.U16)
    (window_scale : Option Std.U8)
    (sack_permitted : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg)
    (ends : conn.Ends)
    (now : Std.U64)
    {b : conn.Bound} {l : Option Std.U16} {m : Option Bool} {n : Std.U64} (h : Has b l m n self) :
    Out b l m n (user.Conn.accept_syn coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self mss window_scale sack_permitted seg ends now) id := by
  unfold user.Conn.accept_syn
  outer_run [user_Conn_accept_syn_with_mtu_out]

end TcpLayerOuter

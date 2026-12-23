import TcpLayer.Lemmas.Frame.Outer.Run
import TcpLayer.Lemmas.Frame.Outer.UserConnStartSending
import TcpLayer.Lemmas.Frame.Outer.ArriveConnAgree
import TcpLayer.Lemmas.Frame.Outer.ConnConnRefreshColdMask
import TcpLayer.Lemmas.Frame.Outer.ArriveConnOfferSynWindow

/-! # `user.Conn.accept_syn_with_mtu` keeps the row's bound address and listener port

A successful run of `user.Conn.accept_syn_with_mtu` leaves the row's `bound` and `listener_port` as they
were: only OPEN, the SYN-cookie seat and `reset_closed_in_place` write them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerOuter

theorem user_Conn_accept_syn_with_mtu_out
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
    (mtu : Std.U32)
    {b : conn.Bound} {l : Option Std.U16} {m : Option Bool} {n : Std.U64} (h : Has b l m n self) :
    Out b l m n (user.Conn.accept_syn_with_mtu coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self mss window_scale sack_permitted seg ends now mtu) id := by
  unfold user.Conn.accept_syn_with_mtu
  outer_run [user_Conn_start_sending_out, arrive_Conn_agree_out, conn_Conn_refresh_cold_mask_out, arrive_Conn_offer_syn_window_out]

/-- The row that takes a <SYN> in LISTEN records no end and is released as before. -/
theorem accept_syn_with_mtu_no_end {B E : Type}
    {iR : core.convert.AsRef B (Slice Std.U8)} {iM : core.convert.AsMut B (Slice Std.U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c c' : conn.Conn B E} {mss : Option Std.U16} {scale : Option Std.U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {ends : conn.Ends}
    {now : Std.U64} {mtu : Std.U32} (quiet : c.incarnation.ended = none)
    (run : user.Conn.accept_syn_with_mtu iR iM eR eM c mss scale sack seg ends now mtu = ok c') :
    c'.incarnation.ended = none ∧ c'.orphaned = c.orphaned :=
  Out.no_end (user_Conn_accept_syn_with_mtu_out iR iM eR eM c mss scale sack seg ends now mtu)
    quiet run

end TcpLayerOuter

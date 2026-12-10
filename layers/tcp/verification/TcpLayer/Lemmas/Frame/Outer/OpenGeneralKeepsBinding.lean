import TcpLayer.Lemmas.Frame.Outer.ArriveConnArriveOpenGeneralWith

/-! # A synchronized row's arrival keeps its binding

A successful `arrive_open_general_with` (the same-ACK receive run among them) leaves the
row's listener port and bound address as they were. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerOuter

theorem open_general_keeps_binding {B E : Type}
    {iR : core.convert.AsRef B (Slice Std.U8)} {iM : core.convert.AsMut B (Slice Std.U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c c' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice Std.U8}
    {sack : Std.Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : Std.U8} {ce : Bool}
    {reply : arrive.Reply}
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c')) :
    c'.listener_port = c.listener_port ∧ c'.bound = c.bound :=
  let kept := Out.kept (arrive_Conn_arrive_open_general_with_out iR iM eR eM c sg bytes sack sack_len ce) hrun
  ⟨kept.2, kept.1⟩

end TcpLayerOuter

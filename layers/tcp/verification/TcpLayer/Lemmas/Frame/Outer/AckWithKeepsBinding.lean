import TcpLayer.Lemmas.Frame.Outer.ArriveConnArriveAckWith

/-! # The ACK check keeps the row's binding

A successful `arrive_ack_with` leaves the row's listener port and bound address as they
were. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerOuter

theorem ack_with_keeps_binding {B E : Type}
    {iR : core.convert.AsRef B (Slice Std.U8)} {iM : core.convert.AsMut B (Slice Std.U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c c' : conn.Conn B E} {sg : arrive.Seg}
    {sack : Std.Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : Std.U8}
    {reply : arrive.Step}
    (hrun : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (reply, c')) :
    c'.listener_port = c.listener_port ∧ c'.bound = c.bound :=
  let kept := Out.kept (arrive_Conn_arrive_ack_with_out iR iM eR eM c sg sack sack_len) hrun
  ⟨kept.2, kept.1⟩

/-- The ACK check records no end on the row. -/
theorem ack_with_no_end {B E : Type}
    {iR : core.convert.AsRef B (Slice Std.U8)} {iM : core.convert.AsMut B (Slice Std.U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c c' : conn.Conn B E} {sg : arrive.Seg}
    {sack : Std.Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : Std.U8}
    {reply : arrive.Step} (quiet : c.incarnation.ended = none)
    (hrun : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (reply, c')) :
    c'.incarnation.ended = none :=
  (Out.no_end (arrive_Conn_arrive_ack_with_out iR iM eR eM c sg sack sack_len) quiet hrun).1

end TcpLayerOuter

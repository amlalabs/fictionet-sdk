import TcpLayer.Inv.TopInv.RowDefs.InitialNone
import TcpLayer.Lemmas.Frame.Outer.ArriveConnArriveOpenGeneralWith

/-! # A synchronized row's arrival counts no segment of the initial window

`iw_sent` is raised by `sent_cold` alone, so after `arrive_open_general_with` it is as before, or
none when the row was reset. The `initial_none` clause of `RowSlotWfWith` follows. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerOuter

theorem open_general_initial_none {B E : Type}
    {iR : core.convert.AsRef B (Slice Std.U8)} {iM : core.convert.AsMut B (Slice Std.U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c c' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice Std.U8}
    {sack : Std.Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : Std.U8} {ce : Bool}
    {reply : arrive.Reply}
    (kept : TcpLayerTopInv.InitialNone c.send.iss c.send.max c.send_cold.iw_sent)
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (iss : c'.send.iss = c.send.iss) (max : c'.send.max = c.send.max) :
    TcpLayerTopInv.InitialNone c'.send.iss c'.send.max c'.send_cold.iw_sent :=
  kept.of_run (Out.initial (arrive_Conn_arrive_open_general_with_out iR iM eR eM c sg bytes sack sack_len ce) run)
    iss (by rw [max])

end TcpLayerOuter

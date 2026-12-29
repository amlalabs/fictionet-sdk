import TcpLayer.Effect.Arrive.OpenTimerStep
import TcpLayer.Inv.TopInv.RowDefs.DeferredFirst

/-! # A synchronized row's arrival puts no first segment off

The `deferred_first` clause of `RowSlotWfWith` after `arrive_open_general_with`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerOuter

theorem open_general_deferred_first {B E : Type}
    {iR : core.convert.AsRef B (Slice Std.U8)} {iM : core.convert.AsMut B (Slice Std.U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {c c' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice Std.U8}
    {sack : Std.Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : Std.U8} {ce : Bool}
    {reply : arrive.Reply}
    (kept : TcpLayerTopInv.DeferredFirst c.retrans.first_handoff c.send.una c.send.max)
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce = ok (reply, c'))
    (unacked : c.state = .SynReceived → c.send.una = c.send.iss) (within : c'.send.una.val ≤ c'.send.max.val)
    (board : TcpLayerSackInv.SackBoardInv lw c) :
    TcpLayerTopInv.DeferredFirst c'.retrans.first_handoff c'.send.una c'.send.max :=
  have step := TcpEffect.arrive_open_general_with_timer run unacked board
  kept.of_frame step.handoff step.una step.max within

end TcpLayerOuter

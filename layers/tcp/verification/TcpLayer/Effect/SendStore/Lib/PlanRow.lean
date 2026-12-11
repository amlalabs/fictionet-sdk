import TcpLayer.Effect.SendStore.Walk
import FictionetLayerTcp.Groups.PLAN_AGAIN
import TcpLayer.Effect.SendStore.Arrive.RetransmissionAllowed
import TcpLayer.Effect.SendStore.Output.Hold
import TcpLayer.Effect.SendStore.Output.RestartAfterIdle
import TcpLayer.Effect.SendStore.Lib.SeatSynIss

/-! # `plan_row` keeps the send buffer's storage

A run of `plan_row` on the row `self` answers a row whose send buffer has the
storage of `self`'s (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.plan_row»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {key : Array Std.U8 32#usize}
    {built : output.Built}
    {now : Std.U64}
    {x0 : Std.U8}
    {r : conn.Conn B E}
    {x2 : output.Built}
    (h : _root_.fictionet_layer_tcp.plan_row coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self key built now = ok (x0, r, x2)) :
    r.send_buffer.storage = self.send_buffer.storage := by
  unfold _root_.fictionet_layer_tcp.plan_row at h
  store_walk

end TcpSendStore

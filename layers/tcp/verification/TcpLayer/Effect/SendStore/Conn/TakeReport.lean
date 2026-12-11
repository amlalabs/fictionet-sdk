import TcpLayer.Effect.SendStore.Walk
import FictionetLayerTcp.Groups.conn_Conn_refresh_has_report
import TcpLayer.Effect.SendStore.Conn.RefreshHasReport

/-! # `conn::Conn::take_report` keeps the send buffer's storage

A run of `conn.Conn.take_report` on the row `self` answers a row whose send buffer has the
storage of `self`'s (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.conn.Conn.take_report»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {x0 : Option conn.Report}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.conn.Conn.take_report coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self = ok (x0, r)) :
    r.send_buffer.storage = self.send_buffer.storage := by
  unfold _root_.fictionet_layer_tcp.conn.Conn.take_report at h
  store_walk

end TcpSendStore

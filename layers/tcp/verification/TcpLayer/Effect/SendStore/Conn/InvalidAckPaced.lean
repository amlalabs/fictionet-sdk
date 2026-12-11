import TcpLayer.Effect.SendStore.Walk
import TcpLayer.Effect.Conn.InvalidAckPaced

/-! # `conn::Conn::invalid_ack_paced` keeps the send buffer's storage

A run of `conn.Conn.invalid_ack_paced` on the row `self` answers a row whose send buffer has the
storage of `self`'s, read through `invalid_ack_paced_eq` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.conn.Conn.invalid_ack_paced»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {length : Std.U64}
    {x0 : Bool}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.conn.Conn.invalid_ack_paced coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self length = ok (x0, r)) :
    r.send_buffer.storage = self.send_buffer.storage := by
  store_read _root_.TcpEffect.invalid_ack_paced_eq

end TcpSendStore

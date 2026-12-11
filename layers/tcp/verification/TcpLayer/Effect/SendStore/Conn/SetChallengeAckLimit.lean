import TcpLayer.Effect.SendStore.Walk
import TcpLayer.Effect.Conn.SetChallengeAckLimit

/-! # `conn::Conn::set_challenge_ack_limit` keeps the send buffer's storage

A run of `conn.Conn.set_challenge_ack_limit` on the row `self` answers a row whose send buffer has the
storage of `self`'s, read through `conn.Conn.set_challenge_ack_limit_eq` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.conn.Conn.set_challenge_ack_limit»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {limit : Std.U32}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.conn.Conn.set_challenge_ack_limit coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self limit = ok r) :
    r.send_buffer.storage = self.send_buffer.storage := by
  store_read _root_.fictionet_layer_tcp.conn.Conn.set_challenge_ack_limit_eq

end TcpSendStore

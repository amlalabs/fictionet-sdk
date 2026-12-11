import TcpLayer.Effect.SendStore.Walk
import TcpLayer.Effect.Conn.SetChallengeAckInterval

/-! # `conn::Conn::set_challenge_ack_interval` keeps the send buffer's storage

A run of `conn.Conn.set_challenge_ack_interval` on the row `self` answers a row whose send buffer has the
storage of `self`'s, read through `conn.Conn.set_challenge_ack_interval_eq` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.conn.Conn.set_challenge_ack_interval»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {interval_ms : Std.U64}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.conn.Conn.set_challenge_ack_interval coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self interval_ms = ok r) :
    r.send_buffer.storage = self.send_buffer.storage := by
  store_read _root_.fictionet_layer_tcp.conn.Conn.set_challenge_ack_interval_eq

end TcpSendStore

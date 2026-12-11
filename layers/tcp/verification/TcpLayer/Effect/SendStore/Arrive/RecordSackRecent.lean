import TcpLayer.Effect.SendStore.Walk
import TcpLayer.Effect.Arrive.RecordSackRecent

/-! # `arrive::Conn::record_sack_recent` keeps the send buffer's storage

A run of `arrive.Conn.record_sack_recent` on the row `self` answers a row whose send buffer has the
storage of `self`'s, read through `record_sack_recent_eq` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.arrive.Conn.record_sack_recent»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {start : Std.U64}
    {«end» : Std.U64}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.record_sack_recent coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self start «end» = ok r) :
    r.send_buffer.storage = self.send_buffer.storage := by
  store_read _root_.TcpEffect.record_sack_recent_eq

end TcpSendStore

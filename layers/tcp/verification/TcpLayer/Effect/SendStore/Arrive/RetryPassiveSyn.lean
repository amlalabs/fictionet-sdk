import TcpLayer.Effect.SendStore.Walk
import TcpLayer.Effect.Arrive.RetryPassiveSyn
import TcpLayer.Effect.SendStore.Conn.InvalidAckPaced

/-! # `arrive::Conn::retry_passive_syn` keeps the send buffer's storage

A run of `arrive.Conn.retry_passive_syn` on the row `self` answers a row whose send buffer has the
storage of `self`'s, read through `retry_passive_syn_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.arrive.Conn.retry_passive_syn»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {seg : arrive.Seg}
    {lifted_seq : Std.U64}
    {paws : Bool}
    {unsent : Bool}
    {x0 : Option arrive.Reply}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.retry_passive_syn coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg lifted_seq paws unsent = ok (x0, r)) :
    r.send_buffer.storage = self.send_buffer.storage := by
  store_read _root_.TcpEffect.retry_passive_syn_effect

end TcpSendStore

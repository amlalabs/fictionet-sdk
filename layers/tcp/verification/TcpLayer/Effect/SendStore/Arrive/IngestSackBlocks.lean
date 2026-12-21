import TcpLayer.Effect.SendStore.Walk
import TcpLayer.Effect.Arrive.IngestSackBlocks
import TcpLayer.Effect.SendStore.Arrive.EpRoundCheck
import TcpLayer.Effect.SendStore.Conn.RefreshColdMask

/-! # `arrive::Conn::ingest_sack_blocks` keeps the send buffer's storage

A run of `arrive.Conn.ingest_sack_blocks` on the row `self` answers a row whose send buffer has the
storage of `self`'s, read through `ingest_sack_blocks_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.arrive.Conn.ingest_sack_blocks»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : Std.U8}
    {inspect_new : Bool}
    {new_una : Std.U64}
    {x0 : Bool}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.ingest_sack_blocks coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self sack sack_len inspect_new new_una = ok (x0, r)) :
    r.send_buffer.storage = self.send_buffer.storage := by
  store_read _root_.TcpEffect.ingest_sack_blocks_effect

end TcpSendStore

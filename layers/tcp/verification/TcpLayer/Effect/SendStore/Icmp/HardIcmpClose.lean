import TcpLayer.Effect.SendStore.Walk
import TcpLayer.Effect.Icmp.HardIcmpClose
import TcpLayer.Effect.SendStore.Arrive.CloseRow
import TcpLayer.Effect.SendStore.Arrive.PassiveBackToListen
import TcpLayer.Effect.SendStore.Conn.RefreshColdMask
import TcpLayer.Effect.SendStore.Ring.Clear

/-! # `icmp::Conn::hard_icmp_close` keeps the send buffer's storage

A run of `icmp.Conn.hard_icmp_close` on the row `self` answers a row whose send buffer has the
storage of `self`'s, read through `hard_icmp_close_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.icmp.Conn.hard_icmp_close»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.icmp.Conn.hard_icmp_close coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self = ok r) :
    r.send_buffer.storage = self.send_buffer.storage := by
  store_read _root_.TcpLayerHardIcmpClose.hard_icmp_close_effect

end TcpSendStore

import TcpLayer.Effect.SendStore.Walk
import TcpLayer.Effect.Icmp.IcmpErrorWithQuote
import TcpLayer.Effect.SendStore.Icmp.PathMtu

/-! # `icmp::Conn::icmp_error_with_quote` keeps the send buffer's storage

A run of `icmp.Conn.icmp_error_with_quote` on the row `self` answers a row whose send buffer has the
storage of `self`'s, read through `icmp_error_with_quote_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.icmp.Conn.icmp_error_with_quote»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {message : fictionet_interface_datagrams.IcmpMessage}
    {v6 : Bool}
    {quoted_seq : Std.U32}
    {quoted_total_len : Std.U16}
    {quoted_ihl_bytes : Std.U16}
    {x0 : icmp.Effect}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.icmp.Conn.icmp_error_with_quote coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self message v6 quoted_seq quoted_total_len quoted_ihl_bytes = ok (x0, r)) :
    r.send_buffer.storage = self.send_buffer.storage := by
  store_read _root_.TcpEffect.icmp_error_with_quote_effect

end TcpSendStore

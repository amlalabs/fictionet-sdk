import TcpLayer.Effect.SendStore.Walk
import TcpLayer.Effect.Conn.ApplySetting
import TcpLayer.Effect.SendStore.Alive.SetFinTimeout
import TcpLayer.Effect.SendStore.Alive.SetKeepAlive
import TcpLayer.Effect.SendStore.Alive.SetKeepAliveIntvl
import TcpLayer.Effect.SendStore.Alive.SetKeepAliveProbes
import TcpLayer.Effect.SendStore.Alive.SetUserTimeout
import TcpLayer.Effect.SendStore.Conn.SetChallengeAckInterval
import TcpLayer.Effect.SendStore.Conn.SetChallengeAckLimit
import TcpLayer.Effect.SendStore.Conn.SetCongestionControl
import TcpLayer.Effect.SendStore.Conn.SetEcn
import TcpLayer.Effect.SendStore.Conn.SetHopLimit
import TcpLayer.Effect.SendStore.Conn.SetR2
import TcpLayer.Effect.SendStore.Conn.SetReports
import TcpLayer.Effect.SendStore.Conn.SetTimestamps
import TcpLayer.Effect.SendStore.Conn.SetTos
import TcpLayer.Effect.SendStore.User.SetNagle

/-! # `conn::Conn::apply_setting` keeps the send buffer's storage

A run of `conn.Conn.apply_setting` on the row `self` answers a row whose send buffer has the
storage of `self`'s, read through `conn.Conn.apply_setting_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.conn.Conn.apply_setting»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {setting : fictionet_interface_streams.tcp.TcpSetting}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.conn.Conn.apply_setting coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self setting = ok r) :
    r.send_buffer.storage = self.send_buffer.storage := by
  store_read _root_.fictionet_layer_tcp.conn.Conn.apply_setting_effect

end TcpSendStore

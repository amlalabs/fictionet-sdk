import TcpLayer.Effect.SendStore.Walk
import FictionetLayerTcp.Groups.arrive_Conn_enter_sack_recovery
import TcpLayer.Effect.SendStore.Arrive.CapSuccessiveLoss
import TcpLayer.Effect.SendStore.Arrive.InitRecoveryBudget
import TcpLayer.Effect.SendStore.Conn.ClearLimitedTransmit
import TcpLayer.Effect.SendStore.Conn.RefreshColdMask

/-! # `arrive::Conn::enter_sack_recovery` keeps the send buffer's storage

A run of `arrive.Conn.enter_sack_recovery` on the row `self` answers a row whose send buffer has the
storage of `self`'s (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.arrive.Conn.enter_sack_recovery»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {ece_block : Bool}
    {advancing_ack : Bool}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.enter_sack_recovery coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self ece_block advancing_ack = ok r) :
    r.send_buffer.storage = self.send_buffer.storage := by
  unfold _root_.fictionet_layer_tcp.arrive.Conn.enter_sack_recovery at h
  store_walk

end TcpSendStore

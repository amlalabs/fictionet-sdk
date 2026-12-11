import TcpLayer.Effect.SendStore.Walk
import FictionetLayerTcp.Groups.arrive_Conn_ep_round_check
import TcpLayer.Effect.SendStore.Arrive.CapSuccessiveLoss
import TcpLayer.Effect.SendStore.Arrive.EpRoundCheck
import TcpLayer.Effect.SendStore.Arrive.InitRecoveryBudget
import TcpLayer.Effect.SendStore.Arrive.SackRecovery
import TcpLayer.Effect.SendStore.Conn.ClearLimitedTransmit
import TcpLayer.Effect.SendStore.Conn.EndLimitedCredit
import TcpLayer.Effect.SendStore.Conn.RefreshColdMask

/-! # `arrive::Conn::duplicate` keeps the send buffer's storage

A run of `arrive.Conn.duplicate` on the row `self` answers a row whose send buffer has the
storage of `self`'s (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.arrive.Conn.duplicate»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {window : Std.U16}
    {ece_block : Bool}
    {new_sack : Bool}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.duplicate coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self window ece_block new_sack = ok r) :
    r.send_buffer.storage = self.send_buffer.storage := by
  unfold _root_.fictionet_layer_tcp.arrive.Conn.duplicate at h
  store_walk

end TcpSendStore

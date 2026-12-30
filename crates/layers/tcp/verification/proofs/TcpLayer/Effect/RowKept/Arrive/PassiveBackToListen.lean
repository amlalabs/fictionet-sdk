import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Arrive.PassiveBackToListen
import TcpLayer.Effect.RowKept.Arrive.ListenAgain

/-! # `arrive::Conn::passive_back_to_listen` keeps its row (`RowKept`)

A run of `arrive.Conn.passive_back_to_listen` on the row `self` answers a row `r` with
`RowKept r self`, read through `passive_back_to_listen_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.arrive.Conn.passive_back_to_listen»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.passive_back_to_listen coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
      coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self = ok r)
    (passive : self.incarnation.opened = .Passive) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  kept_read _root_.TcpLayerPassiveBackToListen.passive_back_to_listen_effect

end TcpRowKept

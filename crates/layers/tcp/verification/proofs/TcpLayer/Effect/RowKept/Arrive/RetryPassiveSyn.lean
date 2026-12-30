import TcpLayer.Effect.RowKept.Arrive.EcnOff
import TcpLayer.Effect.RowKept.Conn.RefreshColdMask
import TcpLayer.Effect.Arrive.RetryPassiveSyn
import TcpLayer.Effect.RowKept.Conn.InvalidAckPaced

/-! # `arrive::Conn::retry_passive_syn` keeps its row (`RowKept`)

A run of `arrive.Conn.retry_passive_syn` on the row `self` answers a row `r` with
`RowKept r self`, read through `retry_passive_syn_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

/-- What the repeated SYN says about ECN keeps the row (`RowKept`). -/
theorem «TcpEffect.repeatedSynEcn» {B E : Type} {seat : Seat}
    {iR : core.convert.AsRef B (Slice Std.U8)} {iM : core.convert.AsMut B (Slice Std.U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row heard : conn.Conn B E} {seg : arrive.Seg}
    (h : _root_.TcpEffect.repeatedSynEcn iR iM eR eM row seg = ok heard) : RowKept eM seat heard row := by
  unfold _root_.TcpEffect.repeatedSynEcn at h
  split at h
  · obtain rfl := Library.ok_inj h
    exact ⟨rfl, .same rfl rfl, id, rfl, .same rfl⟩
  · exact («fictionet_layer_tcp.conn.Conn.refresh_cold_mask» h).trans ⟨rfl, .same rfl rfl, «TcpEffect.ecnOffIf», rfl, .same rfl⟩

theorem «fictionet_layer_tcp.arrive.Conn.retry_passive_syn»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {seg : arrive.Seg}
    {lifted_seq : Std.U64}
    {paws : Bool}
    {unsent : Bool}
    {x0 : Option arrive.Reply}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.retry_passive_syn coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg lifted_seq paws unsent = ok (x0, r)) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  kept_read _root_.TcpEffect.retry_passive_syn_effect

end TcpRowKept

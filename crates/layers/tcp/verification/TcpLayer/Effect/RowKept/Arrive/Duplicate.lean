import TcpLayer.Effect.Arrive.DeferralMark
import TcpLayer.Effect.Arrive.DuplicateSteps
import TcpLayer.Effect.RowKept.Kept

/-! # `arrive::Conn::duplicate` keeps its row (`RowKept`)

A run of `arrive.Conn.duplicate` on the row `self` answers a row `r` with
`RowKept r self`: `duplicate_writes` lists what it writes, and `duplicate_mark` keeps the mark. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.arrive.Conn.duplicate»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {seg : arrive.Seg}
    {ece_block : Bool}
    {new_sack : Bool}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.duplicate coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg ece_block new_sack = ok r) :
    RowKept r self := by
  have mark := TcpEffect.duplicate_mark h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, rfl⟩ :=
    TcpEffect.duplicate_writes _ _ _ _ h
  exact ⟨rfl, fun marked => ⟨fun clear => marked (mark.trans clear), rfl, rfl, id⟩, .same rfl⟩

end TcpRowKept

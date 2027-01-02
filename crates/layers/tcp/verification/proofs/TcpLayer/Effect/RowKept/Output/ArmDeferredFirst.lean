import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Output.ArmDeferredFirst
import TcpLayer.Effect.RowKept.Conn.SetRetransmit

/-! # `output::Conn::arm_deferred_first` keeps its row (`RowKept`)

A run of `output.Conn.arm_deferred_first` on the row `self` answers a row `r` with
`RowKept r self`, read through `arm_deferred_first_eq` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.output.Conn.arm_deferred_first»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {plan : output.Plan}
    {now : Std.U64}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.output.Conn.arm_deferred_first coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self plan now = ok r) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  rw [_root_.TcpEffect.arm_deferred_first_eq] at h
  obtain rfl := Library.ok_inj h
  split
  · next armed =>
    have none_ := (_root_.TcpEffect.armDeferredEligible_iff.mp armed).empty
    have lasts : Lasts seat (_root_.TcpEffect.armDeferredRow self now) self :=
      ⟨le_rfl, id, .inr (.inr fun _ => .inr ⟨rfl, fun _ ⟨waits, since⟩ => ⟨.inl rfl, by
        have put := waits.resolve_right (by rw [none_]; exact lt_irrefl _)
        change (_root_.TcpEffect.armDeferredRetrans self now).retry_since = _
        simp only [_root_.TcpEffect.armDeferredRetrans, put, since]⟩⟩)⟩
    unfold _root_.TcpEffect.armDeferredRow
    kept_close
  · kept_close

end TcpRowKept

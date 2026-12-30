import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Arrive.AcceptAck
import TcpLayer.Effect.RowKept.Alive.ArmIdle
import TcpLayer.Effect.RowKept.Alive.ZwpAcked
import TcpLayer.Effect.RowKept.Arrive.AdvanceUnaInner
import TcpLayer.Effect.RowKept.Arrive.AfterAck
import TcpLayer.Effect.RowKept.Arrive.Duplicate
import TcpLayer.Effect.RowKept.Arrive.EnterSackRecovery
import TcpLayer.Effect.RowKept.Arrive.HandleEce
import TcpLayer.Effect.RowKept.Arrive.IngestSackBlocks
import TcpLayer.Effect.RowKept.Arrive.TakeWindow

/-! # `arrive::Conn::accept_ack` keeps its row (`RowKept`)

A run of `arrive.Conn.accept_ack` on the row `self` answers a row `r` with
`RowKept r self`, read stage by stage from its run (`TcpEffect.accept_ack_effect`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.arrive.Conn.accept_ack»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : Std.U8}
    {ack : Std.U64}
    {x0 : arrive.Step}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.accept_ack coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg sack sack_len ack = ok (x0, r)) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  cases (TcpEffect.accept_ack_effect _ _ _ _ self seg sack sack_len ack (x0, r)).mp h with
  | time_wait => exact .same rfl rfl rfl
  | @active offered newSack eceBlock s1 s2 s3 s4 s5 s6 s7 out _ _ sackS eceS ackS recS winS zwpS idleS after =>
    have e1 : RowKept coreconvertAsMutESliceRunInst seat s1 self := by
      cases sackS <;> (kept_facts; kept_close)
    have e2 : RowKept coreconvertAsMutESliceRunInst seat s2 s1 := by
      cases eceS <;> (kept_facts; kept_close)
    have e3 : RowKept coreconvertAsMutESliceRunInst seat s3 s2 := by
      cases ackS <;> (kept_facts; kept_close)
    have e4 : RowKept coreconvertAsMutESliceRunInst seat s4 s3 := by
      cases recS <;> (kept_facts; kept_close)
    have e5 : RowKept coreconvertAsMutESliceRunInst seat s5 s4 := by
      cases winS <;> (kept_facts; kept_close)
    have e6 : RowKept coreconvertAsMutESliceRunInst seat s6 s5 := by
      cases zwpS <;> (kept_facts; kept_close)
    have e7 : RowKept coreconvertAsMutESliceRunInst seat s7 s6 := by
      cases idleS <;> (kept_facts; kept_close)
    have e8 : RowKept coreconvertAsMutESliceRunInst seat r s7 :=
      TcpRowKept.«fictionet_layer_tcp.arrive.Conn.after_ack» after
    exact e8.trans (e7.trans (e6.trans (e5.trans (e4.trans (e3.trans (e2.trans (e1)))))))

end TcpRowKept

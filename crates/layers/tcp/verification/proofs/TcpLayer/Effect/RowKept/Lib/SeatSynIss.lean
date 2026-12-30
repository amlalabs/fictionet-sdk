import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Tcp.SeatSynIssNumber
import TcpLayer.Effect.RowKept.User.SeatIss

/-! # `seat_syn_iss` keeps its row (`RowKept`)

A run of `seat_syn_iss` on the row `self` answers a row `r` with
`RowKept r self`, read through `seat_syn_iss_run`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.seat_syn_iss»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {key : Array Std.U8 32#usize} {micros : Std.U64}
    {now : Std.U64} {seat : Seat}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.seat_syn_iss coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
      coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self key micros now = ok r)
    (unsent : _root_.TcpEffect.synUnsent self = true) (within : (Seat.clock key micros now).Within seat) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  obtain ⟨chosen, number, _, clock, is, seats, rfl⟩ := _root_.TcpEffect.seat_syn_iss_run h
  refine seat_iss_gives seats ((_root_.TcpEffect.synUnsent_true _).mp unsent).1 fun _ sum =>
    ⟨chosen, number, within.numbers _ _ _ ⟨rfl, clock⟩, sum, ?_⟩
  exact is.imp_right fun ⟨_, before, last, top, floor⟩ => ⟨_, before, last, top, floor⟩

end TcpRowKept

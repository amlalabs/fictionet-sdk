import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.User.SeatIss

/-! # `user::Conn::seat_iss` keeps its row but for the number (`RowKept`)

What the number is, its caller says: `start_sending` leaves it to be chosen, `seat_syn_iss` chooses it. So the row here is the one
answered with the number still to be chosen, as an OPEN leaves it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.user.Conn.seat_iss»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {iss : Std.U32}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.user.Conn.seat_iss coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self iss = ok r) :
    RowKept coreconvertAsMutESliceRunInst seat.opening { r with incarnation := { r.incarnation with isn := .Due } } self := by
  kept_read _root_.TcpEffect.seat_iss_effect

/-- The row seated at a number that a choice gives at `time`. -/
theorem seat_iss_gives {B E : Type} {seat : Seat}
    {iR : core.convert.AsRef B (Slice Std.U8)} {iM : core.convert.AsMut B (Slice Std.U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {self r : conn.Conn B E} {number : U32} {time : U64} (h : user.Conn.seat_iss iR iM eR eM self number = ok r)
    (due : self.incarnation.isn = .Due)
    (gives : ∀ iss, seq.CYCLE + core.convert.num.FromU64U32.from number = ok iss → seat.Gives self.incarnation.ends time iss) :
    RowKept eM seat { r with incarnation.isn_chosen_at := time } self := by
  have kept := «fictionet_layer_tcp.user.Conn.seat_iss» (seat := seat) h
  refine ⟨kept.storage, kept.mark, PlainKept.trans (b := { r with incarnation := { r.incarnation with isn := .Due } }) (.same rfl)
    kept.plain, kept.runs, ?_⟩
  cases (_root_.TcpEffect.seat_iss_effect _ _ _ _ _ _ _).mp h <;> exact ⟨fun _ => .inr (.inl (gives _ ‹_›)),
    fun _ due => (nomatch due.1), kept.number.listens, .inr fun settled =>
      ⟨fun passive => ⟨(settled passive).1, fun _ => rfl⟩, fun passive opens =>
        nomatch due.symm.trans ((settled passive).2 (opens.resolve_left (settled passive).1))⟩⟩

end TcpRowKept

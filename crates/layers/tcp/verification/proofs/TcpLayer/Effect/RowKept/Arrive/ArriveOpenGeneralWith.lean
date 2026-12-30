import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Arrive.ArriveOpenGeneralWith
import TcpLayer.Effect.RowKept.Alive.Heard
import TcpLayer.Effect.RowKept.Arrive.AckBeforeSynAck
import TcpLayer.Effect.RowKept.Arrive.ArriveAckWith
import TcpLayer.Effect.RowKept.Arrive.ArriveOpenSyn
import TcpLayer.Effect.RowKept.Arrive.ArriveReset
import TcpLayer.Effect.RowKept.Arrive.ArriveText
import TcpLayer.Effect.RowKept.Arrive.CrossingSynAckArrived
import TcpLayer.Effect.RowKept.Arrive.NoteTimestamp
import TcpLayer.Effect.RowKept.Arrive.RetryPassiveSyn
import TcpLayer.Effect.RowKept.Arrive.SynAckEcn
import TcpLayer.Effect.RowKept.Arrive.TimeWaitAgain
import TcpLayer.Effect.RowKept.Conn.InvalidAckPaced
import TcpLayer.Effect.RowKept.Conn.RefreshColdMask

/-! # `arrive::Conn::arrive_open_general_with` keeps its row (`RowKept`)

A run of `arrive.Conn.arrive_open_general_with` on the row `self` answers a row `r` with
`RowKept r self`, read through `arrive_open_general_with_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

/-- The ECN setting of an old SYN,ACK keeps its row (`RowKept`). -/
theorem «TcpEffect.GoSynAckEcn»
    {B E : Type} {seat : Seat}
    {iR : core.convert.AsRef B (Slice Std.U8)} {iM : core.convert.AsMut B (Slice Std.U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row4 entered : conn.Conn B E} {seg : arrive.Seg} {syn : Bool}
    (h : _root_.TcpEffect.GoSynAckEcn iR iM eR eM row4 seg syn entered) :
    RowKept eM seat entered row4 := by
  cases syn with
  | true =>
    obtain ⟨_, settle, refresh⟩ := h
    exact («fictionet_layer_tcp.conn.Conn.refresh_cold_mask» refresh).trans
      («fictionet_layer_tcp.arrive.Conn.syn_ack_ecn» settle)
  | false => exact (h : entered = row4) ▸ .same rfl rfl rfl

/-- The `Go` tail keeps its row (`RowKept`). -/
theorem «TcpEffect.GoTail»
    {B E : Type} {seat : Seat}
    {iR : core.convert.AsRef B (Slice Std.U8)} {iM : core.convert.AsMut B (Slice Std.U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row1 row' : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice Std.U8} {ce acc : Bool}
    {length : Std.U64}
    (h : _root_.TcpEffect.GoTail iR iM eR eM row1 seg bytes ce acc length row') :
    RowKept eM seat row' row1 := by
  obtain ⟨heard, stamp, -, mark, -, synAck, text, owes⟩ := h
  have kept := «fictionet_layer_tcp.alive.Conn.heard» (seat := seat) heard
  rename_i cwr syn row2 row3 row4 entered row5
  have stamped : RowKept eM seat row3 row1 := by
    cases stamp with
    | noted _ _ note => exact («fictionet_layer_tcp.arrive.Conn.note_timestamp» note).trans kept
    | kept _ => exact kept
  have marked : RowKept eM seat row4 row1 := by
    cases mark with
    | marked _ _ _ refresh => kept_facts; kept_close
    | unmarked _ =>
      refine stamped.written rfl rfl rfl rfl ?_
      unfold plainReads _root_.TcpEffect.ecnCleared
      dsimp only
      (repeat' split) <;> rfl
  have texted : RowKept eM seat row5 row1 :=
    («fictionet_layer_tcp.arrive.Conn.arrive_text» text).trans
      ((«TcpEffect.GoSynAckEcn» synAck).trans marked)
  have answered : RowKept eM seat (_root_.TcpEffect.answerOutside acc length row5) row1 := by
    obtain ⟨_, _, frame⟩ := _root_.TcpEffect.answerOutside_frame acc length row5
    rw [frame]
    exact texted.written rfl rfl rfl
  cases owes with
  | closed _ => exact answered
  | live _ _ => split <;> exact answered.written rfl rfl rfl

theorem «fictionet_layer_tcp.arrive.Conn.arrive_open_general_with»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {seg : arrive.Seg}
    {bytes : Slice Std.U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : Std.U8}
    {ce : Bool}
    {x0 : arrive.Reply}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.arrive_open_general_with coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg bytes sack sack_len ce = ok (x0, r)) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  rw [_root_.TcpEffect.arrive_open_general_with_effect] at h
  cases h
  case go ackWith tail =>
    exact («TcpEffect.GoTail» tail).trans («fictionet_layer_tcp.arrive.Conn.arrive_ack_with» ackWith)
  all_goals (try subst_vars); kept_rels; kept_auto

end TcpRowKept

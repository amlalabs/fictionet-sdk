import TcpLayer.Effect.SendStore.Walk
import TcpLayer.Effect.Arrive.ArriveOpenGeneralWith
import TcpLayer.Effect.SendStore.Alive.Heard
import TcpLayer.Effect.SendStore.Arrive.AckBeforeSynAck
import TcpLayer.Effect.SendStore.Arrive.ArriveAckWith
import TcpLayer.Effect.SendStore.Arrive.ArriveOpenSyn
import TcpLayer.Effect.SendStore.Arrive.ArriveReset
import TcpLayer.Effect.SendStore.Arrive.ArriveText
import TcpLayer.Effect.SendStore.Arrive.CrossingSynAckArrived
import TcpLayer.Effect.SendStore.Arrive.NoteTimestamp
import TcpLayer.Effect.SendStore.Arrive.RetryPassiveSyn
import TcpLayer.Effect.SendStore.Arrive.SynAckEcn
import TcpLayer.Effect.SendStore.Arrive.TimeWaitAgain
import TcpLayer.Effect.SendStore.Conn.InvalidAckPaced
import TcpLayer.Effect.SendStore.Conn.RefreshColdMask

/-! # `arrive::Conn::arrive_open_general_with` keeps the send buffer's storage

A run of `arrive.Conn.arrive_open_general_with` on the row `self` answers a row whose send buffer has the
storage of `self`'s, read through `arrive_open_general_with_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

/-- The ECN setting of an old SYN,ACK keeps the send buffer's storage. -/
theorem «TcpEffect.GoSynAckEcn»
    {B E : Type}
    {iR : core.convert.AsRef B (Slice Std.U8)} {iM : core.convert.AsMut B (Slice Std.U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row4 entered : conn.Conn B E} {seg : arrive.Seg} {syn : Bool}
    (h : _root_.TcpEffect.GoSynAckEcn iR iM eR eM row4 seg syn entered) :
    entered.send_buffer.storage = row4.send_buffer.storage := by
  cases syn with
  | true =>
    obtain ⟨_, settle, refresh⟩ := h
    exact («fictionet_layer_tcp.conn.Conn.refresh_cold_mask» refresh).trans
      («fictionet_layer_tcp.arrive.Conn.syn_ack_ecn» settle)
  | false => exact congrArg (fun row => row.send_buffer.storage) (h : entered = row4)

/-- The `Go` tail keeps the send buffer's storage. -/
theorem «TcpEffect.GoTail»
    {B E : Type}
    {iR : core.convert.AsRef B (Slice Std.U8)} {iM : core.convert.AsMut B (Slice Std.U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row1 row' : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice Std.U8} {ce acc : Bool}
    {length : Std.U64}
    (h : _root_.TcpEffect.GoTail iR iM eR eM row1 seg bytes ce acc length row') :
    row'.send_buffer.storage = row1.send_buffer.storage := by
  obtain ⟨heard, stamp, -, mark, -, synAck, text, owes⟩ := h
  have kept := «fictionet_layer_tcp.alive.Conn.heard» heard
  rename_i cwr syn row2 row3 row4 entered row5
  have stamped : row3.send_buffer.storage = row1.send_buffer.storage := by
    cases stamp with
    | noted _ _ note => exact («fictionet_layer_tcp.arrive.Conn.note_timestamp» note).trans kept
    | kept _ => exact kept
  have marked : row4.send_buffer.storage = row1.send_buffer.storage := by
    cases mark with
    | marked _ _ _ refresh =>
      exact («fictionet_layer_tcp.conn.Conn.refresh_cold_mask» refresh).trans stamped
    | unmarked _ => exact stamped
  have texted : row5.send_buffer.storage = row1.send_buffer.storage :=
    («fictionet_layer_tcp.arrive.Conn.arrive_text» text).trans
      ((«TcpEffect.GoSynAckEcn» synAck).trans marked)
  have answered : (_root_.TcpEffect.answerOutside acc length row5).send_buffer.storage =
      row1.send_buffer.storage := by
    obtain ⟨_, _, frame⟩ := _root_.TcpEffect.answerOutside_frame acc length row5
    rw [frame]
    exact texted
  cases owes with
  | closed _ => exact answered
  | live _ _ => split <;> exact answered

theorem «fictionet_layer_tcp.arrive.Conn.arrive_open_general_with»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {seg : arrive.Seg}
    {bytes : Slice Std.U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : Std.U8}
    {ce : Bool}
    {x0 : arrive.Reply}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.arrive_open_general_with coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg bytes sack sack_len ce = ok (x0, r)) :
    r.send_buffer.storage = self.send_buffer.storage := by
  rw [_root_.TcpEffect.arrive_open_general_with_effect] at h
  cases h
  case go ackWith tail =>
    exact («TcpEffect.GoTail» tail).trans («fictionet_layer_tcp.arrive.Conn.arrive_ack_with» ackWith)
  all_goals (try subst_vars); store_rels; store_auto

end TcpSendStore

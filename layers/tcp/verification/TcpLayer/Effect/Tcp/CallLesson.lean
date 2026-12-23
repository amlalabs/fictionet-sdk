import TcpLayer.Effect.Stream.NamedMut
import TcpLayer.Effect.Stream.SendRoom
import TcpLayer.Effect.Tcp.FlushRowReset
import TcpLayer.Effect.Tcp.HostAbort
import TcpLayer.Effect.Tcp.HostCall
import TcpLayer.Effect.Tcp.HostClose
import TcpLayer.Effect.Tcp.HostOpenActive
import TcpLayer.Effect.Tcp.HostOpenPassive
import TcpLayer.Effect.Tcp.HostReceive
import TcpLayer.Effect.Tcp.HostSend
import TcpLayer.Effect.Tcp.HostSet
import TcpLayer.Effect.Tcp.LessonWalk
import TcpLayer.Effect.Tcp.Settle
import TcpLayer.Effect.Tcp.TakeGeneralLesson

/-! # The calls of the application preserve the pending path lesson

Every host call, the write in the send room and `Tcp::settle` leave `too_big` as they found it. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.PathLesson

variable {M B E R O : Type} (mem : memory.Memory M B E R O) {s t : Tcp M B E R O} {now : U64}
  {answer : fictionet_interface_streams.tcp.TcpHostAnswer} {who : fictionet_interface_streams.tcp.TcpName}

theorem flush_row_reset_keeps_lesson {slot : Usize} (run : Tcp.flush_row_reset mem s slot = ok t) :
    t.too_big = s.too_big := by
  cases (TcpLayerFlushRowReset.flush_row_reset_effect mem s slot t).mp run with
  | vacant | quiet => rfl
  | owed _ _ owe => rw [owe_with_ts_keeps_lesson mem owe]

theorem named_mut_keeps_lesson {row : Option (conn.Conn B E)} {back : Option (conn.Conn B E) → Tcp M B E R O}
    (run : stream.Tcp.named_mut mem s who = ok (row, back)) (x : Option (conn.Conn B E)) :
    (back x).too_big = s.too_big := by
  cases (named_mut_effect mem s who row back).mp run <;> rfl

theorem send_room_keeps_lesson {room : Option (Slice U8 × Slice U8)}
    {back : Option (Slice U8 × Slice U8) → Tcp M B E R O}
    (run : stream.Tcp.send_room mem s who = ok (room, back)) (x : Option (Slice U8 × Slice U8)) :
    (back x).too_big = s.too_big := by
  cases (send_room_effect mem s who room back).mp run with
  | missing named | live named _ => exact named_mut_keeps_lesson mem named _

private theorem open_active_keeps_lesson {slot : Usize} {here there : fictionet_core.addresses.Address × U16}
    {mtu : U32} (run : Tcp.host_open_active mem s now slot here there mtu = ok (answer, t)) :
    t.too_big = s.too_big := by
  obtain ⟨_, _⟩ := here
  obtain ⟨_, _⟩ := there
  rw [Tcp.host_open_active_eq] at run
  walk_lesson with_reducible (first
    | lesson_return
    | (have bound := Library.bind_ok_inv run; obtain ⟨_, call, run⟩ := bound
       rw [← flush_row_reset_keeps_lesson mem call]))

private theorem open_passive_keeps_lesson {slot : Usize} {port : U16}
    {bound : fictionet_interface_streams.tcp.TcpBound}
    (run : Tcp.host_open_passive mem s slot port bound = ok (answer, t)) : t.too_big = s.too_big := by
  rw [Tcp.host_open_passive_eq] at run
  walk_lesson with_reducible (first
    | lesson_return
    | (have bound := Library.bind_ok_inv run; obtain ⟨_, call, run⟩ := bound
       rw [← flush_row_reset_keeps_lesson mem call]))

private theorem send_keeps_lesson {count : Usize} {urgent : Bool}
    (run : Tcp.host_send mem s now who count urgent = ok (answer, t)) : t.too_big = s.too_big := by
  rw [Tcp.host_send_eq] at run
  walk_lesson with_reducible lesson_return

private theorem receive_keeps_lesson {count : Usize}
    (run : Tcp.host_receive mem s now who count = ok (answer, t)) : t.too_big = s.too_big := by
  rw [Tcp.host_receive_eq] at run
  walk_lesson with_reducible lesson_return

private theorem close_keeps_lesson (run : Tcp.host_close mem s now who = ok (answer, t)) :
    t.too_big = s.too_big := by
  rw [Tcp.host_close_eq] at run
  walk_lesson with_reducible lesson_return

private theorem release_keeps_lesson (run : Tcp.host_release mem s now who = ok (answer, t)) :
    t.too_big = s.too_big := by
  rw [Tcp.host_release_eq] at run
  obtain ⟨⟨row, back⟩, named, run⟩ := Library.bind_ok_inv run
  cases row with
  | none => obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; exact named_mut_keeps_lesson mem named _
  | some row =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact named_mut_keeps_lesson mem named _

private theorem abort_keeps_lesson (run : Tcp.host_abort mem s now who = ok (answer, t)) :
    t.too_big = s.too_big := by
  rw [Tcp.host_abort_eq] at run
  walk_lesson with_reducible lesson_return

private theorem set_keeps_lesson {setting : fictionet_interface_streams.tcp.TcpSetting}
    (run : Tcp.host_set mem s now who setting = ok (answer, t)) : t.too_big = s.too_big := by
  rw [Tcp.host_set_eq] at run
  walk_lesson with_reducible lesson_return

/-- A call of the application preserves the pending path lesson. -/
theorem host_call_keeps_lesson {call : fictionet_interface_streams.tcp.TcpHostCall}
    (run : Tcp.host_call mem s now call = ok (answer, t)) : t.too_big = s.too_big := by
  rw [Tcp.host_call_eq] at run
  obtain ⟨⟨_, stepped⟩, clock, run⟩ := Library.bind_ok_inv run
  rw [← step_clock_keeps_lesson mem clock]
  rw [uncurry_apply_pair] at run
  cases call
  case OpenActive => exact open_active_keeps_lesson mem run
  case OpenPassive => exact open_passive_keeps_lesson mem run
  case SendWritten => exact send_keeps_lesson mem run
  case ReceiveRead => exact receive_keeps_lesson mem run
  case Close => exact close_keeps_lesson mem run
  case Release => exact release_keeps_lesson mem run
  case Abort => exact abort_keeps_lesson mem run
  case Set => exact set_keeps_lesson mem run
  case Status =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    rfl

/-- The settlement of a place preserves the pending path lesson. -/
theorem settle_keeps_lesson {slot : Usize} {done : Bool} (run : Tcp.settle mem s slot = ok (done, t)) :
    t.too_big = s.too_big := by
  rw [Tcp.settle_eq] at run
  walk_lesson with_reducible (first
    | lesson_return
    | (have bound := Library.bind_ok_inv run; obtain ⟨_, call, run⟩ := bound
       rw [← flush_row_reset_keeps_lesson mem call]))

end TcpEffect.PathLesson

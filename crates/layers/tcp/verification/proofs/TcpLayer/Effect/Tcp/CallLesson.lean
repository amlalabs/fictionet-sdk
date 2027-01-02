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
import TcpLayer.Effect.Tcp.ResetsFirst
import TcpLayer.Effect.Tcp.Settle
import TcpLayer.Effect.Tcp.TakeGeneralLesson

/-! # The calls of the application preserve the pending path lesson

Every host call, the write in the send room and `Tcp::settle` leave `aside` as they found it, but for the mark that a SEND
and an active OPEN set. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.PathLesson

variable {M B E R O : Type} (mem : memory.Memory M B E R O) {s t : Tcp M B E R O} {now : U64}
  {answer : fictionet_interface_streams.tcp.TcpHostAnswer} {who : fictionet_interface_streams.tcp.TcpName}

theorem flush_row_reset_keeps_aside {slot : Usize} (run : Tcp.flush_row_reset mem s slot = ok t) :
    aside t = aside s := by
  cases (TcpLayerFlushRowReset.flush_row_reset_effect mem s slot t).mp run with
  | vacant | quiet => rfl
  | owed _ _ owe => rw [owe_with_ts_keeps_aside mem owe]

theorem flush_resets_first_keeps_aside {slot : Usize} {ends : conn.Ends} {opens : Bool}
    (run : Tcp.flush_resets_first mem s slot ends opens = ok t) : aside t = aside s :=
  flush_resets_first_induct (P := fun t => aside t = aside s) run
    (fun one kept => (flush_row_reset_keeps_aside mem one).trans kept)
    (fun marked kept => by obtain ⟨_, rfl⟩ := owed_go_first_frame marked; exact kept) rfl

theorem named_mut_keeps_aside {row : Option (conn.Conn B E)} {back : Option (conn.Conn B E) → Tcp M B E R O}
    (run : stream.Tcp.named_mut mem s who = ok (row, back)) (x : Option (conn.Conn B E)) :
    aside (back x) = aside s := by
  cases (named_mut_effect mem s who row back).mp run <;> rfl

theorem send_room_keeps_aside {room : Option (Slice U8 × Slice U8)}
    {back : Option (Slice U8 × Slice U8) → Tcp M B E R O}
    (run : stream.Tcp.send_room mem s who = ok (room, back)) (x : Option (Slice U8 × Slice U8)) :
    aside (back x) = aside s := by
  cases (send_room_effect mem s who room back).mp run with
  | missing named | live named _ => exact named_mut_keeps_aside mem named _

/-- A dial sets the mark: the next poll chooses its number. -/
private theorem open_active_keeps_aside {slot : Usize} {here there : fictionet_core.addresses.Address × U16}
    {mtu : U32} (run : Tcp.host_open_active mem s now slot here there mtu = ok (answer, t)) : AsideKept s t := by
  obtain ⟨_, _⟩ := here
  obtain ⟨_, _⟩ := there
  rw [Tcp.host_open_active_eq] at run
  walk_lesson with_reducible (first
    | (have result := Library.ok_pair_inj run
       obtain ⟨-, rfl⟩ := result
       first
         | exact ⟨rfl, id⟩
         | exact ⟨rfl, fun _ => rfl⟩)
    | (have bound := Library.bind_ok_inv run; obtain ⟨_, call, run⟩ := bound
       refine (AsideKept.of_eq (flush_resets_first_keeps_aside mem call)).trans ?_))

private theorem open_passive_keeps_aside {slot : Usize} {port : U16}
    {bound : fictionet_interface_streams.tcp.TcpBound}
    (run : Tcp.host_open_passive mem s slot port bound = ok (answer, t)) : aside t = aside s := by
  rw [Tcp.host_open_passive_eq] at run
  walk_lesson with_reducible (first
    | lesson_return
    | (have bound := Library.bind_ok_inv run; obtain ⟨_, call, run⟩ := bound
       rw [← flush_row_reset_keeps_aside mem call]))

/-- A SEND sets the mark for text that no timer runs for. -/
private theorem send_keeps_aside {count : Usize} {urgent : Bool}
    (run : Tcp.host_send mem s now who count urgent = ok (answer, t)) : AsideKept s t := by
  rw [Tcp.host_send_eq] at run
  walk_lesson with_reducible
    (have result := Library.ok_pair_inj run
     obtain ⟨-, rfl⟩ := result
     exact ⟨rfl, fun marked => by simp only [marked, Bool.true_or]⟩)

private theorem receive_keeps_aside {count : Usize}
    (run : Tcp.host_receive mem s now who count = ok (answer, t)) : aside t = aside s := by
  rw [Tcp.host_receive_eq] at run
  walk_lesson with_reducible lesson_return

private theorem close_keeps_aside (run : Tcp.host_close mem s now who = ok (answer, t)) :
    aside t = aside s := by
  rw [Tcp.host_close_eq] at run
  walk_lesson with_reducible lesson_return

private theorem release_keeps_aside (run : Tcp.host_release mem s now who = ok (answer, t)) :
    aside t = aside s := by
  rw [Tcp.host_release_eq] at run
  obtain ⟨⟨row, back⟩, named, run⟩ := Library.bind_ok_inv run
  cases row with
  | none => obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; exact named_mut_keeps_aside mem named _
  | some row =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact named_mut_keeps_aside mem named _

private theorem abort_keeps_aside (run : Tcp.host_abort mem s now who = ok (answer, t)) :
    aside t = aside s := by
  rw [Tcp.host_abort_eq] at run
  walk_lesson with_reducible lesson_return

private theorem set_keeps_aside {setting : fictionet_interface_streams.tcp.TcpSetting}
    (run : Tcp.host_set mem s now who setting = ok (answer, t)) : aside t = aside s := by
  rw [Tcp.host_set_eq] at run
  walk_lesson with_reducible lesson_return

/-- A call of the application preserves the pending path lesson, and the mark if it was set. -/
theorem host_call_keeps_aside {call : fictionet_interface_streams.tcp.TcpHostCall}
    (run : Tcp.host_call mem s now call = ok (answer, t)) : AsideKept s t := by
  rw [Tcp.host_call_eq] at run
  obtain ⟨⟨_, stepped⟩, clock, run⟩ := Library.bind_ok_inv run
  rw [uncurry_apply_pair] at run
  have clocked := step_clock_keeps_aside mem clock
  have quiet (same : aside t = aside stepped) : AsideKept s t := .of_eq (same.trans clocked)
  cases call
  case OpenActive => exact (AsideKept.of_eq clocked).trans (open_active_keeps_aside mem run)
  case OpenPassive => exact quiet (open_passive_keeps_aside mem run)
  case SendWritten => exact (AsideKept.of_eq clocked).trans (send_keeps_aside mem run)
  case ReceiveRead => exact quiet (receive_keeps_aside mem run)
  case Close => exact quiet (close_keeps_aside mem run)
  case Release => exact quiet (release_keeps_aside mem run)
  case Abort => exact quiet (abort_keeps_aside mem run)
  case Set => exact quiet (set_keeps_aside mem run)
  case Status =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact quiet rfl

/-- The settlement of a place preserves the pending path lesson. -/
theorem settle_keeps_aside {slot : Usize} {done : Bool} (run : Tcp.settle mem s slot = ok (done, t)) :
    aside t = aside s := by
  rw [Tcp.settle_eq] at run
  walk_lesson with_reducible (first
    | lesson_return
    | (have bound := Library.bind_ok_inv run; obtain ⟨_, call, run⟩ := bound
       rw [← flush_row_reset_keeps_aside mem call]))

theorem host_call_keeps_lesson {call : fictionet_interface_streams.tcp.TcpHostCall}
    (run : Tcp.host_call mem s now call = ok (answer, t)) : t.too_big = s.too_big := (host_call_keeps_aside mem run).1

theorem send_room_keeps_lesson {room : Option (Slice U8 × Slice U8)}
    {back : Option (Slice U8 × Slice U8) → Tcp M B E R O}
    (run : stream.Tcp.send_room mem s who = ok (room, back)) (x : Option (Slice U8 × Slice U8)) :
    (back x).too_big = s.too_big := congrArg Prod.fst (send_room_keeps_aside mem run x)

theorem settle_keeps_lesson {slot : Usize} {done : Bool} (run : Tcp.settle mem s slot = ok (done, t)) :
    t.too_big = s.too_big := congrArg Prod.fst (settle_keeps_aside mem run)

end TcpEffect.PathLesson

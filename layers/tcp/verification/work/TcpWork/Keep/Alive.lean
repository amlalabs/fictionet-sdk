import Library
import FictionetLayerTcpCounted.alive_Conn_owe_keep_alive
import FictionetLayerTcpCounted.seq_wire
import TcpLayer.Effect.Alive.ArmIdle
import TcpLayer.Effect.Alive.OweKeepAlive
import TcpLayer.Effect.Alive.KeepAliveDue
import TcpLayer.Effect.Alive.IdleDue
import TcpLayer.Effect.User.QueueActiveReset
import TcpWork.Keep.CloseRow

/-! # The idle and keep-alive timers

Arming the idle timer, owing a keep-alive and queueing an active reset set
timers and flags only; a keep-alive or user timeout that gives up deletes
the row (`shrinks_delete_timed_out`). Each is read off its effect lemma. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem shrinks_arm_idle {self out : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.alive.Conn.arm_idle i1 i2 i3 i4 self = ok out) :
    Shrinks self out := by
  rw [TcpEffect.arm_idle_eq] at h
  obtain rfl := Library.ok_inj h
  exact Shrinks.of_eq rfl rfl rfl rfl rfl rfl

theorem shrinks_owe_keep_alive {self out : conn.Conn B E} {now : Std.U64}
    (h : _root_.fictionet_layer_tcp.alive.Conn.owe_keep_alive i1 i2 i3 i4 self now = ok out) :
    Shrinks self out := by
  cases (TcpEffect.owe_keep_alive_effect i1 i2 i3 i4 self now out).mp h <;>
    exact Shrinks.of_eq rfl rfl rfl rfl rfl rfl

theorem shrinks_queue_active_reset {self out : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.user.Conn.queue_active_reset i1 i2 i3 i4 self = ok out) :
    Shrinks self out := by
  rw [TcpEffect.queue_active_reset_eq] at h
  simp only [Std.lift, bind_ok] at h
  obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  split at h
  · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    obtain rfl := Library.ok_inj h
    exact Shrinks.of_eq rfl rfl rfl rfl rfl rfl
  · obtain rfl := Library.ok_inj h
    exact Shrinks.of_eq rfl rfl rfl rfl rfl rfl

theorem shrinks_keep_alive_due {self : conn.Conn B E} {now : Std.U64}
    {p : Bool × conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.alive.Conn.keep_alive_due i1 i2 i3 i4 self now = ok p) :
    Shrinks self p.2 := by
  cases (TcpEffect.keep_alive_due_effect i1 i2 i3 i4 self now p).mp h with
  | abort _ _ _ queue delete =>
    exact (shrinks_queue_active_reset queue).trans (shrinks_delete_timed_out delete)
  | owed => exact Shrinks.of_eq rfl rfl rfl rfl rfl rfl
  | owedAck => exact Shrinks.of_eq rfl rfl rfl rfl rfl rfl
  | restart => exact Shrinks.of_eq rfl rfl rfl rfl rfl rfl

theorem shrinks_idle_rearm {self : conn.Conn B E} {now : Std.U64} {p : Bool × conn.Conn B E}
    (h : TcpEffect.IdleDueRearm i1 i2 i3 i4 self now p) : Shrinks self p.2 := by
  cases h with
  | keepAlive _ keepAlive arm =>
    exact (shrinks_keep_alive_due keepAlive).trans (shrinks_arm_idle arm)
  | keepAliveClosed _ keepAlive => exact shrinks_keep_alive_due keepAlive
  | noKeepAlive _ arm => exact shrinks_arm_idle arm

theorem shrinks_idle_due {self : conn.Conn B E} {now : Std.U64} {p : Bool × conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.alive.Conn.idle_due i1 i2 i3 i4 self now = ok p) :
    Shrinks self p.2 := by
  cases (TcpEffect.idle_due_effect i1 i2 i3 i4 self now p).mp h with
  | quiet => exact Shrinks.refl _
  | rearm _ _ _ _ rearm => exact shrinks_idle_rearm rearm
  | answered _ _ _ _ rearm =>
    exact Shrinks.trans shrinks_frame (shrinks_idle_rearm rearm)
  | close _ _ _ _ _ _ _ clearEarly clearSacked close =>
    rw [TcpEffect.runs_clear_eq] at clearEarly clearSacked
    obtain rfl := Library.ok_inj clearEarly
    obtain rfl := Library.ok_inj clearSacked
    refine Shrinks.trans ?_ (shrinks_close_row close)
    refine Shrinks.of_le ?_ ?_ (Nat.le_refl _) rfl rfl rfl <;> simp

theorem alive.Conn.arm_idle.keep {self out : conn.Conn B E} {c : Nat}
    (h : (alive.Conn.arm_idle i1 i2 i3 i4 self).run = ok (out, c)) : Shrinks self out :=
  shrinks_arm_idle ((alive.Conn.arm_idle.erase i1 i2 i3 i4 self out).mpr ⟨c, h⟩)

theorem alive.Conn.owe_keep_alive.keep {self out : conn.Conn B E} {now : Std.U64} {c : Nat}
    (h : (alive.Conn.owe_keep_alive i1 i2 i3 i4 self now).run = ok (out, c)) :
    Shrinks self out :=
  shrinks_owe_keep_alive ((alive.Conn.owe_keep_alive.erase i1 i2 i3 i4 self now out).mpr ⟨c, h⟩)

theorem user.Conn.queue_active_reset.keep {self out : conn.Conn B E} {c : Nat}
    (h : (user.Conn.queue_active_reset i1 i2 i3 i4 self).run = ok (out, c)) :
    Shrinks self out :=
  shrinks_queue_active_reset
    ((user.Conn.queue_active_reset.erase i1 i2 i3 i4 self out).mpr ⟨c, h⟩)

theorem alive.Conn.keep_alive_due.keep {self : conn.Conn B E} {now : Std.U64}
    {p : Bool × conn.Conn B E} {c : Nat}
    (h : (alive.Conn.keep_alive_due i1 i2 i3 i4 self now).run = ok (p, c)) : Shrinks self p.2 :=
  shrinks_keep_alive_due ((alive.Conn.keep_alive_due.erase i1 i2 i3 i4 self now p).mpr ⟨c, h⟩)

theorem alive.Conn.idle_due.keep {self : conn.Conn B E} {now : Std.U64}
    {p : Bool × conn.Conn B E} {c : Nat}
    (h : (alive.Conn.idle_due i1 i2 i3 i4 self now).run = ok (p, c)) : Shrinks self p.2 :=
  shrinks_idle_due ((alive.Conn.idle_due.erase i1 i2 i3 i4 self now p).mpr ⟨c, h⟩)

end fictionet_layer_tcp.Counted

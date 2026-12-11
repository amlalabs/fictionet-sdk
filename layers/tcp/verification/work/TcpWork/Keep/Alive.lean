import FictionetLayerTcpCounted.alive_Conn_owe_keep_alive
import FictionetLayerTcpCounted.seq_wire
import TcpWork.Keep.CloseRow
import TcpLayer.Effect.Alive.ArmIdle

/-! # The idle timers

`alive.Conn.arm_idle`, `alive.Conn.owe_keep_alive`,
`user.Conn.queue_active_reset`, `alive.Conn.keep_alive_due` and
`alive.Conn.idle_due` set timers, owe a keep-alive or a reset, or close the
row: none raises what a plan reads. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem alive.Conn.arm_idle.keep {self : conn.Conn B E} {out : conn.Conn B E} {c : Nat}
    (h : (alive.Conn.arm_idle i1 i2 i3 i4 self).run = ok (out, c)) : Shrinks self out := by
  have h' := (alive.Conn.arm_idle.erase i1 i2 i3 i4 self out).mpr ⟨c, h⟩
  rw [TcpEffect.arm_idle_eq] at h'
  simp only [Result.ok.injEq] at h'
  subst h'
  exact Shrinks.of_eq rfl rfl rfl rfl rfl rfl

theorem alive.Conn.owe_keep_alive.keep {self : conn.Conn B E} {now : Std.U64} {out : conn.Conn B E} {c : Nat}
    (h : (alive.Conn.owe_keep_alive i1 i2 i3 i4 self now).run = ok (out, c)) : Shrinks self out := by
  unfold alive.Conn.owe_keep_alive at h
  keep_chain h
  keep_close h

theorem user.Conn.queue_active_reset.keep {self : conn.Conn B E}  {out : conn.Conn B E} {c : Nat}
    (h : (user.Conn.queue_active_reset i1 i2 i3 i4 self ).run = ok (out, c)) : Shrinks self out := by
  unfold user.Conn.queue_active_reset at h
  keep_chain h
  keep_close h

theorem alive.Conn.keep_alive_due.keep {self : conn.Conn B E} {now : Std.U64} {p : Bool × conn.Conn B E} {c : Nat}
    (h : (alive.Conn.keep_alive_due i1 i2 i3 i4 self now).run = ok (p, c)) : Shrinks self p.2 := by
  unfold alive.Conn.keep_alive_due at h
  keep_chain h
  keep_close h

theorem alive.Conn.idle_due.keep {self : conn.Conn B E} {now : Std.U64} {p : Bool × conn.Conn B E} {c : Nat}
    (h : (alive.Conn.idle_due i1 i2 i3 i4 self now).run = ok (p, c)) : Shrinks self p.2 := by
  unfold alive.Conn.idle_due at h
  keep_chain h
  keep_close h

end fictionet_layer_tcp.Counted

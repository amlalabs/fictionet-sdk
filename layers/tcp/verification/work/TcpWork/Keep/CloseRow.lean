import Library
import FictionetLayerTcpCounted.conn_Timers_NONE
import TcpLayer.Effect.Arrive.CloseRow
import TcpLayer.Effect.Alive.IdleDue
import TcpWork.Keep.Shrinks

/-! # Closing a row

`arrive.Conn.close_row` moves the row to CLOSED and clears its flight
(`TcpEffect.close_row_eq`); `discard_and_close` and `delete_timed_out`
first empty its queues (`TcpEffect.discard_and_close_eq`,
`TcpEffect.delete_timed_out_effect`). A CLOSED row plans no open span. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem shrinks_close_row {self out : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.close_row i1 i2 i3 i4 self = ok out) :
    Shrinks self out := by
  rw [TcpEffect.close_row_eq] at h
  obtain rfl := Library.ok_inj h
  exact Shrinks.of_closed (Nat.le_refl _) (Nat.le_refl _) (by simp) rfl

theorem shrinks_discard_and_close {self out : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.alive.Conn.discard_and_close i1 i2 i3 i4 self = ok out) :
    Shrinks self out := by
  rw [TcpEffect.discard_and_close_eq] at h
  refine Shrinks.trans ?_ (shrinks_close_row h)
  refine Shrinks.of_le ?_ ?_ (Nat.le_refl _) rfl rfl rfl <;> simp [TcpEffect.discardedRow]

theorem shrinks_delete_timed_out {self out : conn.Conn B E} {report : conn.CloseReport}
    (h : _root_.fictionet_layer_tcp.alive.Conn.delete_timed_out i1 i2 i3 i4 self report = ok out) :
    Shrinks self out := by
  obtain ⟨_, _, early, sacked, -, -, he, hk, hc⟩ :=
    (TcpEffect.delete_timed_out_effect i1 i2 i3 i4 self report out).mp h
  rw [TcpEffect.runs_clear_eq] at he hk
  obtain rfl := Library.ok_inj he
  obtain rfl := Library.ok_inj hk
  refine Shrinks.trans ?_ (shrinks_close_row hc)
  refine Shrinks.of_le ?_ ?_ (Nat.le_refl _) rfl rfl rfl <;>
    simp [TcpEffect.timedOutRow, TcpEffect.discardedRow]

theorem arrive.Conn.close_row.keep {self out : conn.Conn B E} {c : Nat}
    (h : (arrive.Conn.close_row i1 i2 i3 i4 self).run = ok (out, c)) : Shrinks self out :=
  shrinks_close_row ((arrive.Conn.close_row.erase i1 i2 i3 i4 self out).mpr ⟨c, h⟩)

theorem alive.Conn.discard_and_close.keep {self out : conn.Conn B E} {c : Nat}
    (h : (alive.Conn.discard_and_close i1 i2 i3 i4 self).run = ok (out, c)) :
    Shrinks self out :=
  shrinks_discard_and_close ((alive.Conn.discard_and_close.erase i1 i2 i3 i4 self out).mpr ⟨c, h⟩)

theorem alive.Conn.delete_timed_out.keep {self out : conn.Conn B E} {report : conn.CloseReport}
    {c : Nat} (h : (alive.Conn.delete_timed_out i1 i2 i3 i4 self report).run = ok (out, c)) :
    Shrinks self out :=
  shrinks_delete_timed_out
    ((alive.Conn.delete_timed_out.erase i1 i2 i3 i4 self report out).mpr ⟨c, h⟩)

end fictionet_layer_tcp.Counted

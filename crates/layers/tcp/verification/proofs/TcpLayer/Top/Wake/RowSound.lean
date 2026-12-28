import TcpLayer.Effect.Output.Plan
import TcpLayer.Lemmas.Timers.Quiet.WaitsOpen

/-! # What every row of a reached host satisfies (`RowSound`, given by `row_sound`)

The facts a pull of the row rests on: before the connection is open SND.NXT is at most what was sent, what
waits waits on an open connection, and the send buffer and the send edge are in range. A step that changes only
what the row reports, or settles its debt, keeps them (`RowSound.frame`). -/

open Aeneas Aeneas.Std fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

structure RowSound {B E : Type} (row : conn.Conn B E) : Prop where
  order : row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived →
    row.incarnation.send.iss.val ≤ row.incarnation.send.next.val ∧
      row.incarnation.send.next.val ≤ row.incarnation.send.max.val
  waits : TcpLayerTopTimersQuiet.WaitsOpen row
  room : 2 * row.send_buffer.len.val ≤ U64.max
  edge : row.owes = true → row.reset = .None → row.incarnation.retrans.first_handoff = .Deferred →
    (row.incarnation.send.next = row.incarnation.send.una ∧ row.send_buffer.len = 0#usize) ∨
      row.incarnation.send.una.val + max row.incarnation.send.window.val row.incarnation.send.taken.val ≤ U64.max
  open_edge : TcpEffect.Opened row.incarnation.state →
    row.incarnation.send.una.val + max row.incarnation.send.window.val row.incarnation.send.taken.val ≤ U64.max
  untimed : row.incarnation.idle = .Off → row.settings.user_timeout_ms = seq.FAR

theorem RowSound.frame {B E : Type} {row next : conn.Conn B E} (sound : RowSound row)
    (owes : next.owes = true → row.owes = true) (reset : next.reset = row.reset := by rfl)
    (buffer : next.send_buffer = row.send_buffer := by rfl)
    (mask : next.cold_mask = row.cold_mask := by rfl)
    (state : next.incarnation.state = row.incarnation.state := by rfl)
    (send : next.incarnation.send = row.incarnation.send := by rfl)
    (idle : next.incarnation.idle = row.incarnation.idle := by rfl)
    (settings : next.settings = row.settings := by rfl)
    (handoff : next.incarnation.retrans.first_handoff = row.incarnation.retrans.first_handoff := by rfl) : RowSound next where
  order := by rw [state, send]; exact sound.order
  waits :=
    { closed := by
        rw [state, reset]
        exact fun closed ready => sound.waits.closed closed (ready.imp owes fun put_off => by rwa [← mask])
      opened := by
        rw [state, send]
        exact fun live past waits => sound.waits.opened live past
          (waits.of_frame (by rw [buffer]) (by rw [send]) (by rw [send]) (by rw [send])) }
  room := by rw [buffer]; exact sound.room
  edge := by rw [reset, buffer, send, handoff]; exact fun owed => sound.edge (owes owed)
  open_edge := by rw [state, send]; exact sound.open_edge
  untimed := by rw [idle, settings]; exact sound.untimed

end TcpTop

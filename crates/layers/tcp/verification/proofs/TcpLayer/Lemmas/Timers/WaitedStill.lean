import TcpLayer.Effect.Arrive.TakeWindow
import TcpLayer.Effect.Arrive.UpdateWindow
import TcpLayer.Effect.Arrive.UpdateWindowScaled

/-! # `start_wait` a second time

The predicted paths run `start_wait` inside `take_window` or `update_window`, the general path once more at the end
of the arrival. The second run changes nothing (`waitedRow_twice`), also when the steps between them wrote only what
`start_wait` does not read (`waitedRow_still`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopInv

variable {B E : Type}

/-- A row `start_wait` leaves alone stays one when what `start_wait` reads is kept. -/
theorem waitedRow_still {row after : conn.Conn B E} (still : TcpEffect.waitedRow row = row)
    (send : after.incarnation.send = row.incarnation.send) (text : after.send_buffer.len = row.send_buffer.len)
    (now : after.now = row.now) (rto : after.incarnation.rtt.rto = row.incarnation.rtt.rto)
    (handoff : after.incarnation.retrans.first_handoff = row.incarnation.retrans.first_handoff)
    (unprobed : after.incarnation.retrans.probe_ms = row.incarnation.retrans.probe_ms)
    (unowed : after.incarnation.retrans.probe_owed = row.incarnation.retrans.probe_owed)
    (persist : after.incarnation.timers.persist = row.incarnation.timers.persist) :
    TcpEffect.waitedRow after = after := by
  have at_ : TcpEffect.persistFrom after after.now = TcpEffect.persistFrom row row.now := by
    unfold TcpEffect.persistFrom TcpEffect.persistMsOf TcpEffect.rtoMs
    rw [send, now, rto]
  have waits : TcpEffect.waitsWith after (TcpEffect.unsentOf after) =
      TcpEffect.waitsWith row (TcpEffect.unsentOf row) := by
    unfold TcpEffect.waitsWith TcpEffect.unsentOf TcpEffect.finUnsent
    rw [send, text]
  have rowTimers : TcpEffect.waitTimers row = row.incarnation.timers :=
    congrArg (fun r : conn.Conn B E => r.incarnation.timers) still
  suffices same : TcpEffect.waitTimers after = after.incarnation.timers by
    unfold TcpEffect.waitedRow
    rw [same]
  unfold TcpEffect.waitTimers at rowTimers ⊢
  rw [handoff]
  split at rowTimers
  · refine (TcpEffect.waitTimersFrom_cases after after.now).resolve_right fun moved => ?_
    obtain ⟨settled, none_, owed, acked, waiting, sooner, -⟩ := moved
    rw [send] at settled acked
    rw [unprobed] at none_
    rw [unowed] at owed
    rw [waits] at waiting
    rw [at_, persist] at sooner
    unfold TcpEffect.waitTimersFrom at rowTimers
    rw [ite_eq_left ⟨settled, none_, owed, acked, waiting, sooner⟩] at rowTimers
    have moved : TcpEffect.persistFrom row row.now = row.incarnation.timers.persist :=
      congrArg conn.Timers.persist rowTimers
    rw [moved] at sooner
    exact Nat.lt_irrefl _ sooner
  · rfl

/-- `start_wait` twice is `start_wait` once. -/
theorem waitedRow_twice (row : conn.Conn B E) :
    TcpEffect.waitedRow (TcpEffect.waitedRow row) = TcpEffect.waitedRow row := by
  rcases TcpEffect.waitTimers_cases row with same | ⟨-, -, -, moved⟩
  · have still : TcpEffect.waitedRow row = row := by
      unfold TcpEffect.waitedRow
      rw [same]
    rw [still, still]
  · have at_ : TcpEffect.persistFrom (TcpEffect.waitedRow row) (TcpEffect.waitedRow row).now =
        (TcpEffect.waitedRow row).incarnation.timers.persist := by
      show TcpEffect.persistFrom row row.now = (TcpEffect.waitTimers row).persist
      rw [moved]
    have same : TcpEffect.waitTimers (TcpEffect.waitedRow row) = (TcpEffect.waitedRow row).incarnation.timers :=
      (TcpEffect.waitTimers_cases (TcpEffect.waitedRow row)).resolve_right fun again => by
        have sooner := again.2.2.1
        rw [at_] at sooner
        exact Nat.lt_irrefl _ sooner
    unfold TcpEffect.waitedRow at same ⊢
    rw [same]

section
variable (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- `take_window` ends with `start_wait`. -/
theorem take_window_waited {row out : conn.Conn B E} {position una ack window : U64}
    (run : arrive.Conn.take_window iR iM eR eM row position una ack window = ok out) :
    TcpEffect.waitedRow out = out := by
  obtain ⟨-, wait⟩ := TcpEffect.take_window_to_run iR iM eR eM run
  rw [wait]
  exact waitedRow_twice _

/-- `update_window` ends with `start_wait`. -/
theorem update_window_waited {row out : conn.Conn B E} {position ack : U64} {field : U16}
    (run : arrive.Conn.update_window iR iM eR eM row position ack field = ok out) :
    TcpEffect.waitedRow out = out := by
  obtain ⟨-, scaled⟩ := (TcpEffect.update_window_effect iR iM eR eM row position ack field out).mp run
  rw [TcpEffect.update_window_scaled_eq] at scaled
  rw [← Library.ok_inj scaled]
  exact waitedRow_twice _

end

/-- Nothing waits on a row without text whose FIN is sent. -/
theorem waitedRow_sent {row : conn.Conn B E} {at_ : U64} (text : row.send_buffer.len = 0#usize)
    (sent : row.incarnation.send.fin = .Sent at_) (past : at_.val < row.incarnation.send.next.val) :
    TcpEffect.waitedRow row = row :=
  TcpEffect.waitedRow_idle text (by
    unfold TcpEffect.finUnsent
    rw [sent]
    exact decide_eq_false (Nat.not_le_of_lt past))

end TcpLayerTopInv

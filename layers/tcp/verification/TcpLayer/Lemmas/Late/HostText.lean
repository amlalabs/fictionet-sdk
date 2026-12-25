import TcpLayer.Effect.Alive.ArmIdle
import TcpLayer.Effect.Alive.FinWait2
import TcpLayer.Effect.Alive.IdleOn
import TcpLayer.Effect.Arrive.CloseRow
import TcpLayer.Effect.Tcp.FlushRowReset
import TcpLayer.Effect.User.Abort
import TcpLayer.Effect.User.AbortRefusal
import TcpLayer.Effect.User.Close
import TcpLayer.Effect.User.Consume
import TcpLayer.Effect.User.ConsumeCold
import TcpLayer.Effect.User.Release
import TcpLayer.Effect.User.SendWrittenUrgent
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingWindowWaits
import TcpLayer.Lemmas.Timers.Burst.Rows.RefreshColdMaskSpec

/-! # The calls of the application keep the time from which a row counts the wait of its text

They move no timer that the wait reads, and a row that owed a segment still owes it. A CLOSE before the connection
stands and an ABORT leave the row CLOSED. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpEffect TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerLate

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row out : conn.Conn B E}

/-- Text that has waited since some time in `old` has waited since then in `row`. -/
def TextKept (old row : conn.Conn B E) : Prop := ∀ since, TextWaitsFrom old since → TextWaitsFrom row since

theorem TextKept.refl (row : conn.Conn B E) : TextKept row row := fun _ => id

theorem TextKept.trans {a b c : conn.Conn B E} (first : TextKept a b) (second : TextKept b c) : TextKept a c :=
  fun since waits => second since (first since waits)

/-- The row at a later time. -/
theorem TextKept.of_clock {now : U64} (later : row.now.val ≤ now.val) : TextKept row { row with now } :=
  fun _ waits => waits.of_frame id later

private theorem of_refresh (run : conn.Conn.refresh_cold_mask iR iM eR eM row = ok out) : TextKept row out := by
  obtain ⟨_, shaped, deferred⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM row
  obtain rfl := Library.ok_inj (run.symm.trans shaped)
  exact fun _ waits => waits.of_frame (.imp_right deferred.trans_ne)

theorem TextKept.of_send {count : Usize} {urgent : Bool} {answer : core.result.Result Unit user.CallError × conn.Conn B E}
    (run : user.Conn.send_written_urgent iR iM eR eM row count urgent = ok answer) : TextKept row answer.2 := by
  cases (send_written_urgent_effect iR iM eR eM row count urgent answer).mp run with
  | taken => exact fun _ waits => waits.of_frame (.imp_left fun owes => by simp [owes])
  | takenUrgent _ _ _ _ _ _ refresh =>
    exact fun since waits => of_refresh refresh since (waits.of_frame (.imp_left fun owes => by simp [owes]))
  | _ => exact .refl _

theorem TextKept.of_consume {count : Usize} (run : user.Conn.consume iR iM eR eM row count = ok out) :
    TextKept row out := by
  cases (conn_consume_effect iR iM eR eM row count out).mp run with
  | @consumed _ remembered _ _ _ _ remember _ _ update =>
    have kept : TextKept row remembered := by
      unfold consumeRemember at remember
      simp only [lift, bind_ok] at remember
      split at remember
      · cases (consume_cold_effect iR iM eR eM _ remembered).mp remember with
        | past _ _ _ refresh => exact fun since waits => of_refresh refresh since (waits.of_frame id)
        | before => exact fun _ waits => waits.of_frame id
      · obtain rfl := Library.ok_inj remember
        exact fun _ waits => waits.of_frame id
    unfold consumeWindowUpdate at update
    obtain ⟨⟨_, _⟩, _, update⟩ := Library.bind_ok_inv update
    simp only [uncurry_apply_pair] at update
    refine kept.trans ?_
    repeat' (first
      | (obtain rfl := Library.ok_inj update; exact fun _ waits => waits.of_frame id)
      | (obtain rfl := Library.ok_inj update; exact fun _ waits => waits.of_frame fun _ => .inl rfl)
      | (split at update)
      | (obtain ⟨_, _, update⟩ := Library.bind_ok_inv update))

private theorem closed_row (run : arrive.Conn.close_row iR iM eR eM row = ok out) : out.incarnation.state = .Closed := by
  rw [close_row_eq] at run
  obtain rfl := Library.ok_inj run
  rfl

theorem TextKept.of_close {answer : core.result.Result Unit user.CallError × conn.Conn B E}
    (run : user.Conn.close iR iM eR eM row = ok answer) :
    answer.2.incarnation.state = .Closed ∨ TextKept row answer.2 := by
  cases (close_effect iR iM eR eM row answer).mp run with
  | refused => exact .inr (.refl _)
  | @closed next unsent _ prepared _ =>
    have queued : next.incarnation.state = .Closed ∨ (next.owes = true ∧ TextKept row next) := by
      unfold closePrepared at prepared
      split at prepared
      · exact .inl (closed_row prepared)
      · obtain ⟨_, _, prepared⟩ := Library.bind_ok_inv prepared
        exact .inl (closed_row prepared)
      all_goals
        simp only [finQueued, TcpLayerIdleOn.idle_on_eq, bind_ok, arm_idle_eq] at prepared
        repeat' split at prepared
        all_goals
          obtain rfl := Library.ok_inj prepared
          exact .inr ⟨rfl, fun _ waits => waits.of_frame fun _ => .inl rfl⟩
    unfold closeMarked
    split
    · exact queued.imp id fun ⟨owes, kept⟩ => kept.trans fun _ waits => waits.of_frame fun _ => .inl owes
    · exact queued.imp id fun ⟨_, kept⟩ => kept.trans fun _ waits => waits.of_frame id

theorem TextKept.of_release {now : U64} (run : user.Conn.release_application iR iM eR eM row now = ok out) :
    out.incarnation.state = .Closed ∨ TextKept row out := by
  rw [release_application_eq] at run
  split at run
  · obtain rfl := Library.ok_inj run
    exact .inr (.refl _)
  · obtain ⟨clock, read, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, closed⟩, close, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj run
    have later : row.now.val ≤ clock.val := by
      split at read <;> (obtain rfl := Library.ok_inj read; scalar_tac)
    have released : (releasedRow closed).incarnation.state = closed.incarnation.state ∧ TextKept closed (releasedRow closed) := by
      unfold releasedRow armedFinWait2
      dsimp only
      repeat' split
      all_goals exact ⟨rfl, fun _ waits => waits.of_frame id⟩
    exact (TextKept.of_close close).imp released.1.trans fun kept => ((TextKept.of_clock later).trans kept).trans released.2

/-- An ABORT leaves the row CLOSED, or found it so. -/
theorem closed_of_abort {answer : core.result.Result Unit user.CallError × conn.Conn B E}
    (run : user.Conn.abort iR iM eR eM row = ok answer) : answer.2.incarnation.state = .Closed := by
  cases (abort_effect iR iM eR eM row answer).mp run with
  | refused refusal =>
    rw [abort_refusal_eq] at refusal
    have refused := Library.ok_inj refusal
    unfold abortRefusal at refused
    split at refused
    · assumption
    · cases refused
  | aborted _ _ close => exact (closed_row close :)

theorem TextKept.of_setting (kept : TcpLayerTopHandshakeRowSpecs.SettingPreserves row out) : TextKept row out :=
  fun _ waits => waits.of_frame (.imp kept.owes_mono kept.cold_deferred.trans_ne) (congrArg UScalar.val kept.now).ge
    kept.ecn_hold (congrArg UScalar.val kept.timer_retx).ge (congrArg UScalar.val kept.timer_persist).le
    kept.retrans_first kept.retrans_retry

/-- A row that owes a reset hands it to the host. -/
theorem TextKept.of_flush (live : row.incarnation.state ≠ .Closed) :
    TextKept row (TcpLayerFlushRowReset.flushed row) := fun _ waits => waits.of_frame (.imp_left fun owes => by
  unfold TcpLayerFlushRowReset.flushed TcpLayerTickRowForTake.stateClosed
  cases state : row.incarnation.state <;> simp_all)

end TcpLayerLate

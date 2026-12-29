import TcpLayer.Effect.Alive.ArmIdle
import TcpLayer.Effect.Alive.FinWait2
import TcpLayer.Effect.Alive.IdleOn
import TcpLayer.Effect.User.Abort
import TcpLayer.Effect.User.AbortRefusal
import TcpLayer.Effect.User.Close
import TcpLayer.Effect.User.Consume
import TcpLayer.Effect.User.ConsumeCold
import TcpLayer.Effect.User.Release
import TcpLayer.Effect.User.SendWrittenUrgent
import TcpLayer.Effect.Output.TextUntimed
import TcpLayer.Effect.Ring.Commit
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingWindowWaits
import TcpLayer.Lemmas.Late.ClosedRow
import TcpLayer.Lemmas.Late.Rest.Resting
import TcpLayer.Lemmas.Timers.Burst.Rows.RefreshColdMaskSpec

/-! # The calls of the application keep the time from which a row counts the wait of its text

They move no timer that the wait reads, and a row that owed a segment still owes it. Only a SEND brings text to a row
(`TextRests.before_send`). A CLOSE before the connection stands and an ABORT leave the row CLOSED. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpEffect TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerLate

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {old row out : conn.Conn B E}

private theorem of_refresh (run : conn.Conn.refresh_cold_mask iR iM eR eM row = ok out) : SameSend row out := by
  obtain ⟨_, shaped, deferred⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM row
  obtain rfl := Library.ok_inj (run.symm.trans shaped)
  exact { kept := fun _ waits => waits.of_frame (.imp_right deferred.trans_ne) }

theorem TimeKept.of_send {count : Usize} {urgent : Bool} {answer : core.result.Result Unit user.CallError × conn.Conn B E}
    (run : user.Conn.send_written_urgent iR iM eR eM row count urgent = ok answer) : TimeKept row answer.2 := by
  cases (send_written_urgent_effect iR iM eR eM row count urgent answer).mp run with
  | taken => exact fun _ waits => waits.of_frame (.imp_left fun owes => by simp [owes])
  | takenUrgent _ _ _ _ _ _ refresh =>
    exact fun since waits => (of_refresh refresh).kept since (waits.of_frame (.imp_left fun owes => by simp [owes]))
  | _ => exact .refl _

/-- A commit of no octets leaves the ring as it was. -/
private theorem commit_none {old held : ring.Ring B} {count : Usize} (none_ : count = 0#usize)
    (commit : ring.Ring.commit iR iM old count = ok held) : held = old := by
  rw [commit_eq] at commit
  obtain ⟨_, _, commit⟩ := Library.bind_ok_inv commit
  obtain ⟨room, _, commit⟩ := Library.bind_ok_inv commit
  obtain ⟨len, add, commit⟩ := Library.bind_ok_inv commit
  obtain rfl := Library.ok_inj commit
  have grown := TcpLayerScoreboard.add_ok _ _ _ add
  have nothing : (upTo count room).val = 0 := by unfold upTo; split <;> scalar_tac
  rw [show len = old.len from UScalar.eq_of_val_eq (by omega)]

/-- Text that rests after a SEND rested before it, or the SEND took it. Then a persist timer runs, or the row is one that
`text_untimed` finds. -/
theorem TextRests.before_send {count : Usize} {urgent : Bool}
    {answer : core.result.Result Unit user.CallError × conn.Conn B E}
    (run : user.Conn.send_written_urgent iR iM eR eM row count urgent = ok answer) (rests : TextRests answer.2) :
    TextRests row ∨ (count ≠ 0#usize ∧ answer.1 = .Ok () ∧
      (textUntimed answer.2 = false → answer.2.timers.persist ≠ seq.FAR)) := by
  have untimed (off : textUntimed answer.2 = false) : answer.2.timers.persist ≠ seq.FAR := fun far => by
    have text : answer.2.send_buffer.len > 0#usize := rests.text
    simp only [conn.Conn.timers] at far
    simp [textUntimed, rests.una, far, text] at off
  by_cases none_ : count = 0#usize
  · have before {next : conn.Conn B E} (state : next.incarnation.state = row.incarnation.state)
        (send : next.incarnation.send = row.incarnation.send)
        (commit : ring.Ring.commit iR iM row.send_buffer count = ok next.send_buffer) (rests : TextRests next) :
        TextRests row :=
      rests.of_same state.symm send.symm (commit_none none_ commit).symm
    cases (send_written_urgent_effect iR iM eR eM row count urgent answer).mp run with
    | taken _ _ _ _ commit => exact .inl (before (next := plainRow row count _) rfl rfl commit rests)
    | @takenUrgent _ held start _ _ _ _ _ commit _ refresh =>
      exact .inl (before (next := urgentRow row count start held) rfl rfl commit ((of_refresh refresh).resting rests).1)
    | _ => exact .inl rests
  · cases (send_written_urgent_effect iR iM eR eM row count urgent answer).mp run with
    | taken | takenUrgent => exact .inr ⟨none_, rfl, untimed⟩
    | _ => exact .inl rests

theorem SameSend.of_consume {count : Usize} (run : user.Conn.consume iR iM eR eM row count = ok out) :
    SameSend row out := by
  cases (conn_consume_effect iR iM eR eM row count out).mp run with
  | @consumed _ remembered _ _ _ _ remember _ _ update =>
    have kept : SameSend row remembered := by
      unfold consumeRemember at remember
      simp only [lift, bind_ok] at remember
      split at remember
      · cases (consume_cold_effect iR iM eR eM _ remembered).mp remember with
        | past _ _ _ refresh =>
          refine .trans ?_ (of_refresh refresh)
          exact { kept := fun _ waits => waits.of_frame id }
        | before => exact { kept := fun _ waits => waits.of_frame id }
      · obtain rfl := Library.ok_inj remember
        exact { kept := fun _ waits => waits.of_frame id }
    unfold consumeWindowUpdate at update
    obtain ⟨⟨state, _⟩, chosen, update⟩ := Library.bind_ok_inv update
    obtain rfl : remembered.incarnation.state = state := by
      cases found : remembered.incarnation.state <;> rw [found] at chosen <;> exact (Library.ok_pair_inj chosen).1
    simp only [uncurry_apply_pair] at update
    refine kept.trans ?_
    repeat' (first
      | (obtain rfl := Library.ok_inj update; exact { kept := fun _ waits => waits.of_frame id })
      | (obtain rfl := Library.ok_inj update; exact { kept := fun _ waits => waits.of_frame fun _ => .inl rfl })
      | (split at update)
      | (obtain ⟨_, _, update⟩ := Library.bind_ok_inv update))

theorem Resting.of_close {answer : core.result.Result Unit user.CallError × conn.Conn B E}
    (run : user.Conn.close iR iM eR eM row = ok answer) : Resting row answer.2 := by
  cases (close_effect iR iM eR eM row answer).mp run with
  | refused => exact .refl _
  | @closed next unsent _ prepared _ =>
    have queued : Resting row next ∧ (Opened next.incarnation.state → next.owes = true) := by
      have shut (closed : next.incarnation.state = .Closed) :
          Resting row next ∧ (Opened next.incarnation.state → next.owes = true) :=
        ⟨.of_closed closed, fun opened => by simp [Opened, closed] at opened⟩
      unfold closePrepared at prepared
      split at prepared
      · exact shut (closed_row prepared)
      · obtain ⟨_, _, prepared⟩ := Library.bind_ok_inv prepared
        exact shut (closed_row prepared)
      all_goals
        simp only [finQueued, TcpLayerIdleOn.idle_on_eq, bind_ok, arm_idle_eq] at prepared
        repeat' split at prepared
        all_goals
          obtain rfl := Library.ok_inj prepared
          refine ⟨fun rests => ⟨⟨?_, rests.acked, rests.una, rests.next, rests.text, rests.window⟩, fun _ waits =>
            waits.of_frame fun _ => .inl rfl⟩, fun _ => rfl⟩
          have opened := rests.opened
          first
          | exact opened
          | exact .inl (by assumption)
    refine queued.1.trans fun rests => ?_
    unfold closeMarked at rests ⊢
    split at rests <;> rename_i sent <;> simp only [sent, ↓reduceIte]
    · exact SameSend.resting { kept := fun _ waits => waits.of_frame fun _ => .inl (queued.2 rests.opened) } rests
    · exact SameSend.resting { kept := fun _ waits => waits.of_frame id } rests

theorem Resting.of_release {now : U64} (run : user.Conn.release_application iR iM eR eM row now = ok out) :
    Resting row out := by
  rw [release_application_eq] at run
  split at run
  · obtain rfl := Library.ok_inj run
    exact .refl _
  · obtain ⟨clock, read, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, closed⟩, close, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj run
    have clocked : SameSend row { row with now := clock } := { kept := .of_clock (by
      split at read <;> (obtain rfl := Library.ok_inj read; scalar_tac)) }
    have released : SameSend closed (releasedRow closed) := by
      unfold releasedRow armedFinWait2
      dsimp only
      repeat' split
      all_goals exact { kept := fun _ waits => waits.of_frame id }
    exact (clocked.resting.trans (.of_close close)).trans released.resting

/-- An ABORT leaves the row CLOSED, or found it so. -/
theorem Resting.of_abort {answer : core.result.Result Unit user.CallError × conn.Conn B E}
    (run : user.Conn.abort iR iM eR eM row = ok answer) : Resting old answer.2 := by
  refine .of_closed ?_
  cases (abort_effect iR iM eR eM row answer).mp run with
  | refused refusal =>
    rw [abort_refusal_eq] at refusal
    have refused := Library.ok_inj refusal
    unfold abortRefusal at refused
    split at refused
    · assumption
    · cases refused
  | aborted _ _ close => exact (closed_row close :)

theorem SameSend.of_setting (kept : TcpLayerTopHandshakeRowSpecs.SettingPreserves row out) : SameSend row out where
  state := kept.state
  send := kept.send
  buffer := kept.send_buffer
  sacked := kept.sacked
  kept _ waits := waits.of_frame kept.still_due (congrArg UScalar.val kept.now).ge
    kept.ecn_hold (congrArg UScalar.val kept.timer_retx).ge (congrArg UScalar.val kept.timer_persist).le
    kept.retrans_first kept.retrans_retry kept.retrans_una

end TcpLayerLate

import TcpLayer.Lemmas.Timers.Plan.PlanOfTotal
import TcpLayer.Lemmas.Segment.Out.PlanOk
import TcpLayer.Effect.Alive.OweKeepAlive
import TcpLayer.Effect.Output.PlanAsk

/-! # A keep-alive owed is something to send

A row ready for a keep-alive (`TcpEffect.KeepAliveReady`) that owes one does not plan `Nothing` and does
not plan `Held`: what it plans is the keep-alive, or what goes before it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopTimersWake (planOf)
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopTimersPlan

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
  {row : conn.Conn B E} {p : output.Planned}

private theorem text_keep_alive {unsent text : U64}
    (h : output.Conn.plan_new_text iR iM eR eM row unsent text = ok p)
    (owed : row.incarnation.keep_alive_owed = .Owed)
    (empty : row.incarnation.send.max = row.incarnation.send.una)
    (noAck : row.incarnation.ack_owed = false) : p ≠ .Nothing ∧ p ≠ .Held := by
  cases (TcpEffect.plan_new_text_effect iR iM eR eM row unsent text p).mp h with
  | no_ack _ _ _ _ off _ => simp [TcpEffect.planNewTextKeepAliveGuard, owed, empty, noAck] at off
  | _ => exact ⟨nofun, nofun⟩

/-- A keep-alive owed off a closed window, with nothing outstanding and no ACK owed, is planned by `plan_ask`. -/
private theorem ask_goes (owed : row.incarnation.keep_alive_owed = .Owed)
    (empty : row.incarnation.send.max = row.incarnation.send.una) (quiet : TcpEffect.probing row = false)
    (noAck : row.incarnation.ack_owed = false) : output.Conn.plan_ask iR iM eR eM row ≠ ok none := by
  intro none_
  rw [TcpEffect.plan_ask_eq, ite_eq_left (by simp [TcpEffect.askDue, owed, empty, quiet, noAck])] at none_
  obtain ⟨_, _, none_⟩ := Library.bind_ok_inv none_
  cases ok_inj none_

private theorem ecn_keep_alive {unsent : U64}
    (h : output.Conn.plan_ecn_hold iR iM eR eM row unsent = ok p)
    (owed : row.incarnation.keep_alive_owed = .Owed)
    (empty : row.incarnation.send.max = row.incarnation.send.una) (quiet : TcpEffect.probing row = false)
    (noAck : row.incarnation.ack_owed = false) : p ≠ .Nothing ∧ p ≠ .Held := by
  have tail (h : TcpEffect.PlanEcnHoldTail iR iM eR eM row unsent p) : p ≠ .Nothing ∧ p ≠ .Held := by
    cases h with
    | no_ack _ _ none_ _ => exact (ask_goes iR iM eR eM owed empty quiet noAck none_).elim
    | _ => exact ⟨nofun, nofun⟩
  cases (TcpEffect.plan_ecn_hold_effect iR iM eR eM row unsent p).mp h with
  | data => exact ⟨nofun, nofun⟩
  | zero_text _ _ _ _ _ _ _ _ run => exact tail run
  | no_room _ _ _ _ run => exact tail run

private theorem tx_keep_alive {unsent : U64} {counted : Bool}
    (h : output.Conn.plan_new_tx iR iM eR eM row unsent counted = ok p)
    (owed : row.incarnation.keep_alive_owed = .Owed)
    (empty : row.incarnation.send.max = row.incarnation.send.una) (quiet : TcpEffect.probing row = false)
    (noAck : row.incarnation.ack_owed = false) : p ≠ .Nothing ∧ p ≠ .Held := by
  have tail {mss room : U64} {holds : Bool}
      (h : TcpEffect.PlanNewTxTail iR iM eR eM row unsent mss room holds p) : p ≠ .Nothing ∧ p ≠ .Held := by
    cases h with
    | no_ack _ _ none_ _ => exact (ask_goes iR iM eR eM owed empty quiet noAck none_).elim
    | _ => exact ⟨nofun, nofun⟩
  cases (TcpEffect.plan_new_tx_effect iR iM eR eM row unsent counted p).mp h with
  | ecn_hold _ run => exact ecn_keep_alive iR iM eR eM run owed empty quiet noAck
  | send => exact ⟨nofun, nofun⟩
  | zero_text _ _ _ _ _ _ _ _ _ run => exact tail run
  | held_by_ep _ _ _ _ _ _ run => exact tail run

private theorem new_keep_alive (h : output.Conn.plan_no_resend iR iM eR eM row = ok p)
    (owed : row.incarnation.keep_alive_owed = .Owed)
    (empty : row.incarnation.send.max = row.incarnation.send.una) (quiet : TcpEffect.probing row = false)
    (noAck : row.incarnation.ack_owed = false) : p ≠ .Nothing ∧ p ≠ .Held := by
  cases (TcpEffect.plan_no_resend_effect iR iM eR eM row p).mp h with
  | ack_only _ _ none_ => rw [owed] at none_; cases none_
  | cold _ _ _ run =>
    cases (TcpEffect.plan_new_cold_effect iR iM eR eM row _ p).mp run with
    | awaits_ack | limited_transmit => exact ⟨nofun, nofun⟩
    | awaits waits _ =>
      have := TcpEffect.awaitsResent_iff.mp waits
      rw [empty] at this
      omega
    | initial _ _ _ run =>
      cases (TcpEffect.plan_new_initial_effect iR iM eR eM row _ p).mp run with
      | cold_tx _ run => exact tx_keep_alive iR iM eR eM run owed empty quiet noAck
      | hot_pos _ _ _ run => exact text_keep_alive iR iM eR eM run owed empty noAck
      | hot_zero _ _ run => exact text_keep_alive iR iM eR eM run owed empty noAck
    | tx _ _ _ run => exact tx_keep_alive iR iM eR eM run owed empty quiet noAck
  | warm_zero _ _ _ run => exact text_keep_alive iR iM eR eM run owed empty noAck
  | warm_pos _ _ _ _ run => exact text_keep_alive iR iM eR eM run owed empty noAck

variable {M Bf Rn Rw Ow : Type}

theorem keep_alive_owed_plan_not_nothing (mem : memory.Memory M Bf Rn Rw Ow)
    (row : conn.Conn Bf Rn) (p : output.Planned) (run : planOf mem row = ok p)
    (ready : TcpEffect.KeepAliveReady row) (owed : row.incarnation.keep_alive_owed = .Owed) : p ≠ .Nothing := by
  obtain ⟨state, empty, quiet⟩ := ready
  cases noAck : row.incarnation.ack_owed with
  | true =>
    exact ack_owed_plan_not_nothing mem row p run noAck
      (by rcases state with h | h | h <;> rw [h] <;> nofun)
      (by rcases state with h | h | h <;> rw [h] <;> nofun)
      (by rcases state with h | h | h <;> rw [h] <;> nofun)
  | false =>
    unfold planOf at run
    cases (TcpEffect.plan_effect _ _ _ _ row p).mp run with
    | ack other => rcases other with h | h | h <;> rw [h] at state <;> rcases state with h | h | h <;> cases h
    | syn other => rw [other] at state; rcases state with h | h | h <;> cases h
    | synReceived other => rw [other] at state; rcases state with h | h | h <;> cases h
    | opened _ run =>
      cases (TcpEffect.plan_open_effect _ _ _ _ row p).mp run with
      | syn atIss syn seg =>
        rw [TcpEffect.plan_syn_at_iss _ _ _ _ _ atIss] at syn
        obtain rfl := ok_inj syn
        rw [TcpEffect.segment_or_nothing_eq] at seg
        obtain rfl := ok_inj seg
        nofun
      | fresh _ _ _ run => exact new_keep_alive _ _ _ _ run owed empty quiet noAck |>.1
      | owed _ _ run =>
        cases (TcpEffect.plan_owed_effect _ _ _ _ row p).mp run with
        | none _ run => exact new_keep_alive _ _ _ _ run owed empty quiet noAck |>.1
        | _ => nofun
      | _ => nofun

/-- Nor does it wait: with nothing outstanding no resend carries text, so nothing is held back by
the timestamp budget of the millisecond. -/
theorem keep_alive_owed_plan_not_held (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (row : conn.Conn Bf Rn)
    (sack : TcpLayerSackInv.SackBoardInv (runsLaw laws) row)
    (retry : row.flight.retry_end.val ≤ row.incarnation.send.max.val)
    (ready : TcpEffect.KeepAliveReady row) (owed : row.incarnation.keep_alive_owed = .Owed) :
    planOf mem row ≠ ok .Held := by
  obtain ⟨state, empty, quiet⟩ := ready
  intro run
  have noAck := held_plan_ack_not_owed mem row run
    (by rcases state with h | h | h <;> rw [h] <;> nofun)
    (by rcases state with h | h | h <;> rw [h] <;> nofun)
    (by rcases state with h | h | h <;> rw [h] <;> nofun)
  have same : row.incarnation.send.max.val = row.incarnation.send.una.val := congrArg UScalar.val empty
  unfold planOf at run
  cases (TcpEffect.plan_effect _ _ _ _ row _).mp run with
  | ack _ _ run => exact TcpEffect.segment_or_nothing_not_held run
  | syn _ _ run => exact TcpEffect.segment_or_nothing_not_held run
  | synReceived other => rw [other] at state; rcases state with h | h | h <;> cases h
  | opened _ run =>
    cases (TcpEffect.plan_open_effect _ _ _ _ row _).mp run with
    | syn _ _ run => exact TcpEffect.segment_or_nothing_not_held run
    | pathRetryHeld _ _ _ cut capped _ =>
      have positive := TcpEffect.stamp_held_text_positive _ _ _ _ capped
      obtain ⟨_, _, above, _, below, _⟩ := TcpLayerFlight.plan_path_retry_retry_bounds cut positive
      omega
    | fresh _ _ _ run => exact (new_keep_alive _ _ _ _ run owed empty quiet noAck).2 rfl
    | owed _ _ run =>
      cases (TcpEffect.plan_owed_effect _ _ _ _ row _).mp run with
      | none _ run => exact (new_keep_alive _ _ _ _ run owed empty quiet noAck).2 rfl
      | held selected capped =>
        have positive := TcpEffect.stamp_held_text_positive _ _ _ _ capped
        cases (TcpEffect.plan_resend_effect _ _ _ _ row _).mp selected with
        | first _ again =>
          obtain ⟨above, below, _⟩ := TcpLayerSegmentOut.plan_first_ok _ _ _ _ row _ again
          omega
        | lost _ again =>
          obtain ⟨above, below, _⟩ := TcpLayerSackRecovery.plan_lost_within _ _ _ _ (runsLaw laws)
            row _ again sack.apart (fun run inside => (sack.within run inside).2)
          simp only [conn.Conn.send] at above below
          omega

end TcpLayerTopTimersPlan

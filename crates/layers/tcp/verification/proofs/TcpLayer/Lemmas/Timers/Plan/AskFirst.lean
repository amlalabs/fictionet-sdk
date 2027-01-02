import TcpLayer.Lemmas.PathRetry.PlanFacts
import TcpLayer.Lemmas.Timers.OfferRow.PlanOpenUnaLeOrQuiet
import TcpLayer.Lemmas.Timers.Plan.PassedBy
import TcpLayer.Lemmas.Timers.Settled.PlanQuietly

/-! # What asks the peer goes before a bare acknowledgment

When something waits and nothing is in flight, the slow planner (`COLD_TX`) sends a segment that asks (`plan_ask`)
before an acknowledgment that is owed (`asks_first`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect
open TcpLayerTopTimersOfferRow (occ_or_fin plan_resend_hot)

set_option autoImplicit false

namespace TcpLayerTopTimersPlan

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row : conn.Conn B E} {plan asked : output.Plan} {unsent : U64}

private theorem not_occupies (bare : Bare plan) :
    ¬ (0 < plan.text.val ∨ (plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) := by
  rw [bare.1, bare.2]
  simp only [arrive.ACK_eq, arrive.SYN_eq, arrive.FIN_eq]
  decide

private theorem ecn_hold (ask : output.Conn.plan_ask iR iM eR eM row = ok (some asked)) (bare : Bare plan)
    (run : output.Conn.plan_ecn_hold iR iM eR eM row unsent = ok (.Segment plan)) : plan = asked := by
  have tail (rest : PlanEcnHoldTail iR iM eR eM row unsent (.Segment plan)) : plan = asked := by
    generalize is : output.Planned.Segment plan = out at rest
    cases rest with
    | bare_fin => cases is; exact absurd (.inr (occ_or_fin _)) (not_occupies bare)
    | ask _ _ run => cases is; exact Option.some.inj (Library.ok_inj (run.symm.trans ask))
    | ack _ _ none_ => cases Library.ok_inj (none_.symm.trans ask)
    | no_ack _ _ none_ => cases Library.ok_inj (none_.symm.trans ask)
  cases (plan_ecn_hold_effect ..).mp run with
  | data _ _ _ _ _ _ _ some_ => exact absurd (.inl some_) (not_occupies bare)
  | zero_text _ _ _ _ _ _ _ _ rest | no_room _ _ _ _ rest => exact tail rest

private theorem new_tx {counted : Bool} (ask : output.Conn.plan_ask iR iM eR eM row = ok (some asked)) (bare : Bare plan)
    (run : output.Conn.plan_new_tx iR iM eR eM row unsent counted = ok (.Segment plan)) : plan = asked := by
  have tail {mss tsRoom : U64} {epHolds : Bool}
      (rest : PlanNewTxTail iR iM eR eM row unsent mss tsRoom epHolds (.Segment plan)) : plan = asked := by
    generalize is : output.Planned.Segment plan = out at rest
    cases rest with
    | persist_text _ _ _ _ some_ => cases is; exact absurd (.inl some_) (not_occupies bare)
    | ask _ _ run => cases is; exact Option.some.inj (Library.ok_inj (run.symm.trans ask))
    | ack _ _ none_ => cases Library.ok_inj (none_.symm.trans ask)
    | no_ack _ _ none_ => cases Library.ok_inj (none_.symm.trans ask)
  cases (plan_new_tx_effect ..).mp run with
  | ecn_hold _ run => exact ecn_hold ask bare run
  | send _ _ _ _ _ _ _ _ goes =>
    rcases goes with some_ | rfl
    · exact absurd (.inl some_) (not_occupies bare)
    · exact absurd (.inr (occ_or_fin _)) (not_occupies bare)
  | zero_text _ _ _ _ _ _ _ _ _ rest | held_by_ep _ _ _ _ _ _ rest => exact tail rest

private theorem new_ (ask : output.Conn.plan_ask iR iM eR eM row = ok (some asked)) (bare : Bare plan)
    (waits : waitsWith row (unsentOf row) = true) (cold : (row.incarnation.cold_mask &&& conn.COLD_TX) ≠ 0#u8)
    (idle : row.incarnation.send.una = row.incarnation.send.max)
    (run : output.Conn.plan_no_resend iR iM eR eM row = ok (.Segment plan)) : plan = asked := by
  cases (plan_no_resend_effect ..).mp run with
  | ack_only none_ noFin =>
    rw [conn.Conn.unsent_eq] at none_
    rw [waitsWith_eq_false.mpr ⟨Library.ok_inj none_, by simp [finUnsent, noFin]⟩] at waits
    cases waits
  | warm_zero _ _ hot | warm_pos _ _ hot => exact absurd (cold_tx_clear hot) cold
  | cold _ _ _ run =>
    cases (plan_new_cold_effect ..).mp run with
    | awaits_ack awaits =>
      have := awaitsResent_iff.mp awaits
      rw [idle] at this
      omega
    | limited_transmit _ run =>
      cases (plan_limited_transmit_effect ..).mp run with
      | planned _ _ _ _ _ _ _ _ _ _ _ _ _ goes =>
        refine absurd (.inl (Nat.pos_of_ne_zero fun none_ => ?_)) (not_occupies bare)
        simp [planLimitedTransmitBlocked, UScalar.eq_equiv, show _ = 0 from none_] at goes
    | tx _ _ _ run => exact new_tx ask bare run
    | initial _ _ _ run =>
      cases (plan_new_initial_effect ..).mp run with
      | cold_tx _ run => exact new_tx ask bare run
      | hot_pos hot | hot_zero hot => exact absurd hot cold

/-- **With nothing in flight the slow planner asks the peer before it sends an acknowledgment alone.** -/
theorem asks_first (ask : output.Conn.plan_ask iR iM eR eM row = ok (some asked)) (bare : Bare plan)
    (opened : Opened row.incarnation.state) (past : row.incarnation.send.next ≠ row.incarnation.send.iss)
    (waits : waitsWith row (unsentOf row) = true) (cold : (row.incarnation.cold_mask &&& conn.COLD_TX) ≠ 0#u8)
    (idle : row.incarnation.send.una = row.incarnation.send.max) (law : PoolProofs.Lawful eR eM)
    (sack : TcpLayerSackInv.SackBoardInv law row) (mss : row.incarnation.congestion.mss.val ≤ 65535)
    (retryEnd : row.flight.retry_end.val ≤ row.incarnation.send.max.val)
    (run : output.Conn.plan iR iM eR eM row = ok (.Segment plan)) : plan = asked := by
  cases (plan_open_effect ..).mp ((plan_of_opened iR iM eR eM opened).symm.trans run) with
  | syn atIss => exact absurd atIss past
  | fresh _ _ _ run => exact new_ ask bare waits cold idle run
  | pathRetry _ _ _ retry =>
    exact absurd ((TcpLayerPathRetryPlan.occupies retry).imp_right And.right) (not_occupies bare)
  | pathRetryAck _ _ _ retry held => exact (path_retry_not_held idle retryEnd retry held).elim
  | owed _ _ run =>
    cases (plan_owed_effect ..).mp run with
    | none _ run => exact new_ ask bare waits cold idle run
    | direct resend => exact absurd (plan_resend_hot _ _ _ _ law row plan resend).2.2 (not_occupies bare)
    | held_ack resend held => exact (resend_not_held idle law sack mss resend held).elim

end TcpLayerTopTimersPlan

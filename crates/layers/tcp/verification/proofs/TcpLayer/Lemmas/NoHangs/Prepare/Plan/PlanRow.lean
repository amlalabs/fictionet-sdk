import TcpLayer.Lemmas.NoHangs.Prepare.Plan.Seat
import TcpLayer.Effect.Tcp.PlanRow
import TcpLayer.Effect.Output.ResumeWait
import TcpLayer.Effect.User.SynUnsent
import TcpLayer.Effect.Output.RestartAfterIdle
import TcpLayer.Effect.Conn.TimersSettle
import TcpLayer.Lemmas.RetransAllowed
import TcpLayer.Lemmas.Timers.Burst.Rows.TickIfNotDeferredBurstLe

/-! # `plan_row` does not raise `rowSilent`

`plan_row_silent_le`: planning a row's segment at `now` seats its ISS when
its first SYN is still to go (`seat_syn_iss_silent_le`), and otherwise
writes back only what `rowSilent` barely sees (`PlanStep`): the row's clock,
cwnd after an idle restart, the persist timer, `owes := false` when it owes
nothing or is held, and `resend := No` for a denied retransmission. The row
after is `SeatReady` again, so the second plan after a restart
(`PLAN_AGAIN`) is covered too. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv (HasFourTuple)
open TcpLayerTopTimersBurst TcpLayerTopTimersBurstRows
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerNoHangs

theorem SeatReady.of_planStep {Bf Rn : Type} {row row' : conn.Conn Bf Rn} (h : SeatReady row)
    {e : Nat} (p : PlanStep e row row') : SeatReady row' := by
  refine ⟨fun hi hs hm => ?_, fun syn => by rw [p.send]; exact h.received (p.state ▸ syn)⟩
  rw [p.isn] at hi; rw [p.state] at hs; rw [p.send] at hm
  obtain ⟨hu, hn, hrep, hfin⟩ := h.unsent hi hs hm
  exact ⟨by rw [p.send]; exact hu, by rw [p.send]; exact hn, by rw [p.flight]; exact hrep,
    by rw [p.send]; exact hfin⟩

/-- `hold` changes only the persist timer and the wake time. -/
theorem hold_plan_step {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row row' : conn.Conn B E) (floor : 1000 ≤ row.incarnation.rtt.rto.val)
    (h : output.Conn.hold iR iM eR eM row now = ok row') : PlanStep now.val row row' := by
  obtain ⟨_, _, rfl, sooner⟩ := hold_persist iR iM eR eM floor h
  exact { PlanStep.refl now.val row with ask := askBit_persist_le fun _ _ => sooner }

/-- What waits from `since` changes only the persist timer, before the first probe, and the wake time. -/
theorem waited_plan_step {B E : Type} (e : Nat) (row : conn.Conn B E) (since : U64) :
    PlanStep e row (TcpEffect.waitedFrom row since) := by
  unfold TcpEffect.waitedFrom
  rcases TcpEffect.waitTimersFrom_cases row since with same | ⟨-, unprobed, -, -, -, -, moved⟩
  · rw [same]; exact .refl e row
  · rw [moved]
    exact { PlanStep.refl e row with ask := askBit_persist_le fun _ probed => absurd unprobed probed }

/-- **`plan_row` does not raise `rowSilent`**, and leaves its row `SeatReady`. -/
theorem plan_row_silent_le {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (key : Std.Array U8 32#usize) {micros : Std.U64}
    (row row' : conn.Conn B E) (built built' : output.Built) (res : U8)
    (hready : SeatReady row) (floor : HasFourTuple row.incarnation.state → 1000 ≤ row.incarnation.rtt.rto.val)
    (h : plan_row iR iM eR eM row key micros built now = ok (res, row', built')) :
    (∀ m, rowSilent now.val m row' ≤ rowSilent now.val m row) ∧ SeatReady row' ∧
      row'.incarnation.state = row.incarnation.state ∧ row'.incarnation.rtt = row.incarnation.rtt := by
  simp only [TcpEffect.plan_row_eq] at h
  obtain ⟨clock, readClock, h⟩ := bind_ok_inv h
  obtain ⟨bsyn, hbsyn, h⟩ := bind_ok_inv h
  obtain ⟨row1, hrow1, h⟩ := bind_ok_inv h
  have h1 : (∀ m, rowSilent now.val m row1 ≤ rowSilent now.val m row) ∧ SeatReady row1 ∧
      row1.incarnation.state = row.incarnation.state ∧ row1.incarnation.rtt = row.incarnation.rtt := by
    cases bsyn with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrow1
      obtain rfl := ok_inj hrow1
      exact ⟨fun _ => le_refl _, hready.of_same rfl rfl rfl (.inr rfl), rfl, rfl⟩
    | true =>
      simp only [↓reduceIte] at hrow1
      rw [TcpEffect.syn_unsent_eq] at hbsyn
      obtain ⟨hi, hst, hm⟩ := (TcpEffect.synUnsent_true _).mp (Result.ok_injective hbsyn)
      obtain ⟨le, step⟩ := seat_syn_iss_silent_le iR iM eR eM { row with now := clock } row1 key now
        (hready.of_same rfl rfl rfl (.inr rfl)) hi hst hm hrow1
      exact ⟨le now.val, .of_seated step.seated step.una, step.state, step.rtt⟩
  suffices hs : PlanStep now.val row1 row' from
    ⟨fun m => (hs.silent_le m).trans (h1.1 m), h1.2.1.of_planStep hs, hs.state.trans h1.2.2.1, hs.rtt.trans h1.2.2.2⟩
  obtain ⟨waited, waitRun, h⟩ := bind_ok_inv h
  have waitStep : PlanStep now.val row1 waited := by
    cases (TcpEffect.resume_wait_effect iR iM eR eM row1 waited).mp waitRun with
    | closed | held => exact waited_plan_step _ row1 _
    | nothing | fits => exact .refl _ row1
  have floor : HasFourTuple waited.incarnation.state → 1000 ≤ waited.incarnation.rtt.rto.val := fun live => by
    rw [waitStep.rtt, h1.2.2.2]
    exact floor (h1.2.2.1 ▸ waitStep.state ▸ live)
  refine waitStep.trans ?_
  clear waitRun waitStep
  obtain ⟨pl, planRun, h⟩ := bind_ok_inv h
  cases pl with
  | Segment p =>
    dsimp only at h
    by_cases hasText : p.text > 0#u64
    case' neg =>
      rw [ite_eq_right hasText] at h
      let planned := waited
      have planned_step : PlanStep now.val waited planned := PlanStep.refl _ waited
      have planned_eq : planned = waited := rfl
      rw [← planned_eq] at h
    case' pos =>
      rw [ite_eq_left hasText] at h
      obtain ⟨idle, -, h⟩ := bind_ok_inv h
      obtain ⟨rto, -, h⟩ := bind_ok_inv h
      by_cases idleDue : idle > rto
      case' neg =>
        rw [ite_eq_right idleDue] at h
        let planned := waited
        have planned_step : PlanStep now.val waited planned := PlanStep.refl _ waited
        have planned_eq : planned = waited := rfl
        rw [← planned_eq] at h
      case' pos =>
        rw [ite_eq_left idleDue] at h
        obtain ⟨⟨again, planned⟩, restartRun, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        have planned_step : PlanStep now.val waited planned := by
          obtain ⟨_, _, _, rfl⟩ := TcpEffect.restart_after_idle_shape iR iM eR eM restartRun
          exact { PlanStep.refl now.val _ with owes := .inl rfl }
        by_cases retry : again = true
        case' neg =>
          rw [ite_eq_right retry] at h
        case' pos =>
          rw [ite_eq_left retry] at h
          obtain ⟨-, rfl, -⟩ := Prod.mk.inj (ok_inj h)
          exact planned_step
    all_goals
      by_cases hret : p.seq < planned.incarnation.send.max
      · rw [ite_eq_left hret] at h
        simp only [lift, bind_ok] at h
        obtain ⟨probes, _, h⟩ := bind_ok_inv h
        by_cases asks : ((decide (p.text > 0#u64) || ((p.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) || probes) = true
        · rw [ite_eq_left asks] at h
          obtain ⟨allow, _, h⟩ := bind_ok_inv h
          cases allow with
          | true =>
            simp only [↓reduceIte] at h
            obtain ⟨o, _, h⟩ := bind_ok_inv h
            cases o with
            | none =>
              rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
              rcases Prod.mk.inj hr with ⟨rfl, _⟩
              exact planned_step.trans { PlanStep.refl now.val _ with owes := .inl rfl }
            | some b1 =>
              simp only [lift, bind_ok] at h
              rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
              rcases Prod.mk.inj hr with ⟨rfl, _⟩
              exact planned_step.trans { PlanStep.refl now.val _ with owes := .inl rfl }
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨reached, _, h⟩ := bind_ok_inv h
            obtain ⟨timers, settled, h⟩ := bind_ok_inv h
            have timerFields := denied_persist_timers _ timers reached settled
            have tail (owes : Bool) (hown : owes = planned.owes ∨ owes = false) :
                PlanStep now.val waited { planned with
                  owes := owes,
                  incarnation.timers := timers } := by
              refine planned_step.trans ?_
              rcases timerFields with rfl | ⟨_, rfl⟩
              · exact { PlanStep.refl now.val _ with owes := hown }
              · exact { PlanStep.refl now.val _ with
                  owes := hown, ask := askBit_persist_le fun _ _ => (reachedAt_far _).trans_le (Nat.zero_le _) }
            obtain ⟨ack, _, h⟩ := bind_ok_inv h
            cases ack with
            | none =>
              rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
              rcases Prod.mk.inj hr with ⟨rfl, _⟩
              exact tail false (Or.inr rfl)
            | some plan =>
              obtain ⟨output, _, h⟩ := bind_ok_inv h
              cases output <;> simp only [lift, bind_ok] at h <;>
                rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩ <;>
                rcases Prod.mk.inj hr with ⟨rfl, _⟩ <;>
                exact tail planned.owes (Or.inl rfl)
        · rw [ite_eq_right asks] at h
          obtain ⟨o, _, h⟩ := bind_ok_inv h
          cases o with
          | none =>
            rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
            rcases Prod.mk.inj hr with ⟨rfl, _⟩
            exact planned_step.trans { PlanStep.refl now.val _ with owes := .inl rfl }
          | some b1 =>
            simp only [lift, bind_ok] at h
            rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
            rcases Prod.mk.inj hr with ⟨rfl, _⟩
            exact planned_step.trans { PlanStep.refl now.val _ with owes := .inl rfl }
      · rw [ite_eq_right hret] at h
        obtain ⟨o, _, h⟩ := bind_ok_inv h
        cases o with
        | none =>
          rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
          rcases Prod.mk.inj hr with ⟨rfl, _⟩
          exact planned_step.trans { PlanStep.refl now.val _ with owes := .inl rfl }
        | some b1 =>
          simp only [lift, bind_ok] at h
          rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
          rcases Prod.mk.inj hr with ⟨rfl, _⟩
          exact planned_step.trans { PlanStep.refl now.val _ with owes := .inl rfl }
  | Held =>
    obtain ⟨row2, hhold, h⟩ := bind_ok_inv h
    rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
    rcases Prod.mk.inj hr with ⟨rfl, _⟩
    exact PlanStep.trans (b := { waited with owes := false }) { PlanStep.refl now.val waited with owes := .inr rfl } (hold_plan_step iR iM eR eM now _ row2
      (floor (plan_held_four_tuple iR iM eR eM waited planRun)) hhold)
  | Nothing =>
    rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
    rcases Prod.mk.inj hr with ⟨rfl, _⟩
    exact { PlanStep.refl now.val _ with owes := .inr rfl }

end TcpLayerNoHangs

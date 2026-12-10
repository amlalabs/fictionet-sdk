import TcpLayer.Lemmas.NoHangs.Prepare.Plan.Seat
import TcpLayer.Effect.Tcp.PlanRow
import TcpLayer.Effect.User.SynUnsent
import TcpLayer.Effect.Output.RestartAfterIdle
import TcpLayer.Effect.Output.Hold
import TcpLayer.Effect.Output.ArmPersist
import TcpLayer.Effect.Conn.TimersSettle
import TcpLayer.Lemmas.RetransAllowed
import TcpLayer.Lemmas.Timers.Burst.Rows.RefreshColdMaskSpec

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
open TcpLayerTopTimersBurst TcpLayerTopTimersBurstRows
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerNoHangs

theorem SeatReady.of_planStep {Bf Rn : Type} {row row' : conn.Conn Bf Rn} (h : SeatReady row)
    (p : PlanStep row row') : SeatReady row' := by
  intro hi hs hm
  rw [p.isn] at hi; rw [p.state] at hs; rw [p.send] at hm
  obtain ⟨hu, hn, hrep, hfin, hlost⟩ := h hi hs hm
  refine ⟨by rw [p.send]; exact hu, by rw [p.send]; exact hn, by rw [p.flight]; exact hrep,
    by rw [p.send]; exact hfin, fun hl => ?_⟩
  rw [p.send, p.rxt]
  rcases p.resend with hr | hr
  · rw [hr] at hl; exact hlost hl
  · rw [hr] at hl; cases hl

/-- `hold` changes only the persist timer and the wake time. -/
theorem hold_plan_step {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row row' : conn.Conn B E)
    (h : output.Conn.hold iR iM eR eM row now = ok row') : PlanStep row row' := by
  match (TcpEffect.hold_effect iR iM eR eM row now row').mp h with
  | .mk (self1 := self1) (room := room) (arm_ok := harm) (settle_ok := hset) .. =>
    have ht_fields : (TcpEffect.holdTimers self1 room now).time_wait = self1.incarnation.timers.time_wait ∧
        (TcpEffect.holdTimers self1 room now).idle = self1.incarnation.timers.idle ∧
        (TcpEffect.holdTimers self1 room now).retransmit = self1.incarnation.timers.retransmit ∧
        (TcpEffect.holdTimers self1 room now).ack = self1.incarnation.timers.ack := by
      cases stamps : self1.incarnation.agreed.stamps with
      | Off => simp [TcpEffect.holdTimers, stamps]
      | On =>
        by_cases short : room = 0#u64 ∨ room.val < self1.incarnation.agreed.send_mss.val <;>
          simp [TcpEffect.holdTimers, stamps, short]
    rw [TcpEffect.settle_eq] at hset
    obtain rfl := ok_inj hset
    obtain ⟨tw, idle, retx, ack⟩ := ht_fields
    have first : PlanStep row self1 := by
      cases (TcpEffect.arm_persist_effect iR iM eR eM row now self1).mp harm <;>
        exact ⟨Or.inl rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl⟩
    refine first.trans ⟨Or.inl rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl, tw, rfl, retx, idle, ack,
      rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **`plan_row` does not raise `rowSilent`**, and leaves its row `SeatReady`. -/
theorem plan_row_silent_le {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (key : Std.Array U8 32#usize)
    (row row' : conn.Conn B E) (built built' : output.Built) (res : U8)
    (hready : SeatReady row)
    (h : plan_row iR iM eR eM row key built now = ok (res, row', built')) :
    (∀ e m, rowSilent e m row' ≤ rowSilent e m row) ∧ SeatReady row' := by
  simp only [TcpEffect.plan_row_eq] at h
  obtain ⟨bsyn, hbsyn, h⟩ := bind_ok_inv h
  obtain ⟨row1, hrow1, h⟩ := bind_ok_inv h
  have h1 : (∀ e m, rowSilent e m row1 ≤ rowSilent e m row) ∧ SeatReady row1 := by
    cases bsyn with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrow1
      obtain rfl := ok_inj hrow1
      exact ⟨fun _ _ => le_refl _, hready⟩
    | true =>
      simp only [↓reduceIte] at hrow1
      rw [TcpEffect.syn_unsent_eq] at hbsyn
      obtain ⟨hi, hst, hm⟩ := (TcpEffect.synUnsent_true _).mp (Result.ok_injective hbsyn)
      obtain ⟨le, step⟩ := seat_syn_iss_silent_le iR iM eR eM row row1 key now hready hi hst hm hrow1
      exact ⟨le, SeatReady.of_seated step.seated⟩
  suffices hs : PlanStep row1 row' from
    ⟨fun e m => (hs.silent_le e m).trans (h1.1 e m), h1.2.of_planStep hs⟩
  obtain ⟨pl, _, h⟩ := bind_ok_inv h
  cases pl with
  | Segment p =>
    dsimp only at h
    by_cases hasText : p.text > 0#u64
    case' neg =>
      rw [ite_eq_right hasText] at h
      let planned := row1
      have planned_step : PlanStep row1 planned := PlanStep.refl row1
      have planned_eq : planned = row1 := rfl
      rw [← planned_eq] at h
    case' pos =>
      rw [ite_eq_left hasText] at h
      obtain ⟨idle, -, h⟩ := bind_ok_inv h
      obtain ⟨rto, -, h⟩ := bind_ok_inv h
      by_cases idleDue : idle > rto
      case' neg =>
        rw [ite_eq_right idleDue] at h
        let planned := row1
        have planned_step : PlanStep row1 planned := PlanStep.refl row1
        have planned_eq : planned = row1 := rfl
        rw [← planned_eq] at h
      case' pos =>
        rw [ite_eq_left idleDue] at h
        obtain ⟨⟨again, planned⟩, restartRun, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        have planned_step : PlanStep row1 planned := by
          obtain ⟨_, _, _, rfl⟩ := TcpEffect.restart_after_idle_shape iR iM eR eM restartRun
          exact ⟨Or.inl rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl⟩
        by_cases retry : again = true
        case' neg =>
          rw [ite_eq_right retry] at h
        case' pos =>
          rw [ite_eq_left retry] at h
          obtain ⟨-, rfl, -⟩ := Prod.mk.inj (ok_inj h)
          exact planned_step
    all_goals
      by_cases hret : p.seq < planned.incarnation.send.max
      · simp only [hret, ↓reduceIte, lift, bind_ok] at h
        by_cases htxt : ((decide (p.text > 0#u64) || ((p.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = true)
        · simp only [htxt, ↓reduceIte] at h
          obtain ⟨⟨allow, row2⟩, hchk, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
          obtain ⟨allow', row'', result, denied, allowed⟩ :=
            TcpLayerRetransAllowed.retransmission_allowed_spec iR iM eR eM planned p.flags now
          have heq := Prod.mk.inj (ok_inj (hchk.symm.trans result))
          cases allow with
          | true =>
            rw [heq.2.trans (allowed heq.1.symm).1] at h
            simp only [↓reduceIte] at h
            obtain ⟨i2, _, h⟩ := bind_ok_inv h
            obtain ⟨o, _, h⟩ := bind_ok_inv h
            cases o with
            | none =>
              rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
              rcases Prod.mk.inj hr with ⟨rfl, _⟩
              exact planned_step.trans ⟨Or.inl rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            | some b1 =>
              simp only [lift, bind_ok] at h
              rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
              rcases Prod.mk.inj hr with ⟨rfl, _⟩
              exact planned_step.trans ⟨Or.inl rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          | false =>
            rw [heq.2.trans (denied heq.1.symm).2] at h
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨reached, _, h⟩ := bind_ok_inv h
            obtain ⟨timers, settled, h⟩ := bind_ok_inv h
            have timerFields := denied_persist_timers _ timers reached settled
            have tail (owes : Bool) (hown : owes = planned.owes ∨ owes = false) (at_ : U64) :
                PlanStep row1 { planned with incarnation.resend := conn.Resend.No, owes := owes,
                  now := at_, incarnation.timers := timers } := by
              refine planned_step.trans ?_
              rcases timerFields with rfl | ⟨_, rfl⟩ <;>
                exact ⟨hown, Or.inr rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                  rfl, rfl, rfl, rfl⟩
            obtain ⟨ack, _, h⟩ := bind_ok_inv h
            cases ack with
            | none =>
              rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
              rcases Prod.mk.inj hr with ⟨rfl, _⟩
              exact tail false (Or.inr rfl) planned.now
            | some plan =>
              obtain ⟨at_, _, h⟩ := bind_ok_inv h
              obtain ⟨output, _, h⟩ := bind_ok_inv h
              cases output <;> simp only [lift, bind_ok] at h <;>
                rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩ <;>
                rcases Prod.mk.inj hr with ⟨rfl, _⟩ <;>
                exact tail planned.owes (Or.inl rfl) at_
        · simp only [htxt, ↓reduceIte] at h
          obtain ⟨i2, _, h⟩ := bind_ok_inv h
          obtain ⟨o, _, h⟩ := bind_ok_inv h
          cases o with
          | none =>
            rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
            rcases Prod.mk.inj hr with ⟨rfl, _⟩
            exact planned_step.trans ⟨Or.inl rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          | some b1 =>
            simp only [lift, bind_ok] at h
            rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
            rcases Prod.mk.inj hr with ⟨rfl, _⟩
            exact planned_step.trans ⟨Or.inl rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · simp only [hret, ↓reduceIte] at h
        obtain ⟨i, _, h⟩ := bind_ok_inv h
        obtain ⟨o, _, h⟩ := bind_ok_inv h
        cases o with
        | none =>
          rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
          rcases Prod.mk.inj hr with ⟨rfl, _⟩
          exact planned_step.trans ⟨Or.inl rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        | some b1 =>
          simp only [lift, bind_ok] at h
          rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
          rcases Prod.mk.inj hr with ⟨rfl, _⟩
          exact planned_step.trans ⟨Or.inl rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | Held =>
    obtain ⟨row2, hhold, h⟩ := bind_ok_inv h
    rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
    rcases Prod.mk.inj hr with ⟨rfl, _⟩
    exact PlanStep.trans (b := { row1 with owes := false }) ⟨Or.inr rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl⟩ (hold_plan_step iR iM eR eM now _ row2 hhold)
  | Nothing =>
    rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
    rcases Prod.mk.inj hr with ⟨rfl, _⟩
    exact ⟨Or.inr rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl⟩

end TcpLayerNoHangs

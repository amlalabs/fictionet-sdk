import FictionetLayerTcp
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.RetransAllowed
import TcpLayer.Effect.Tcp.PlanRow
import TcpLayer.Effect.Tcp.SeatSynIss
import TcpLayer.Effect.User.SeatIss
import TcpLayer.Lemmas.User.SeatIssShape
import TcpLayer.Effect.Output.RestartAfterIdle
import TcpLayer.Effect.Output.Hold
import TcpLayer.Effect.Output.ArmPersist

/-! # `plan_row` keeps a row's deferral mark and does not make it owe

`plan_row_cold_owes`: planning a row's segment keeps its `COLD_DEFERRED`
bit, and leaves `owes` as it was, or clears it when it answers no segment
(code 0: nothing to send, the segment held, or the retransmission denied with
no acknowledgment owed). Every write `plan_row` makes (seating the ISS, the
restart after idle, the resend mark a denied retransmission clears, the
persist timer, the row's clock) leaves both alone. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerNoHangs

/-- The row's `COLD_DEFERRED` bit. -/
def coldBit {B E : Type} (c : conn.Conn B E) : Nat :=
  c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val

/-- `before` and `after` share the deferral bit and `owes`. -/
def SameColdOwes {B E : Type} (before after : conn.Conn B E) : Prop :=
  coldBit after = coldBit before ∧ after.owes = before.owes

theorem SameColdOwes.refl {B E : Type} (c : conn.Conn B E) : SameColdOwes c c := ⟨rfl, rfl⟩

theorem SameColdOwes.trans {B E : Type} {a b c : conn.Conn B E}
    (h1 : SameColdOwes a b) (h2 : SameColdOwes b c) : SameColdOwes a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

/-- **`plan_row` keeps the deferral bit, and `owes` unless it answers no segment.** -/
theorem plan_row_cold_owes {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (key : Std.Array U8 32#usize)
    (row row' : conn.Conn B E) (built built' : output.Built) (res : U8)
    (h : plan_row iR iM eR eM row key built now = ok (res, row', built')) :
    coldBit row' = coldBit row ∧ (row'.owes = row.owes ∨ (row'.owes = false ∧ res = 0#u8)) := by
  simp only [TcpEffect.plan_row_eq] at h
  obtain ⟨bsyn, hbsyn, h⟩ := bind_ok_inv h
  obtain ⟨row1, hrow1, h⟩ := bind_ok_inv h
  have h1 : SameColdOwes row row1 := by
    cases bsyn with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrow1
      obtain rfl := ok_inj hrow1
      exact .refl row
    | true =>
      simp only [↓reduceIte] at hrow1
      simp only [TcpEffect.seat_syn_iss_eq] at hrow1
      obtain ⟨_, _, hrow1⟩ := bind_ok_inv hrow1
      obtain ⟨iss1, _, hrow1⟩ := bind_ok_inv hrow1
      obtain ⟨_, hrow1, stamp⟩ := bind_ok_inv hrow1
      obtain ⟨start, _, -, rfl, -⟩ := ((TcpEffect.seat_iss_effect _ _ _ _ _ _ _).mp hrow1).shape
      rw [← ok_inj stamp]
      exact ⟨rfl, rfl⟩
  obtain ⟨pl, _, h⟩ := bind_ok_inv h
  cases pl with
  | Segment p =>
    dsimp only at h
    by_cases hasText : p.text > 0#u64
    case' neg =>
      rw [ite_eq_right hasText] at h
      let planned := row1
      have planned_eq : planned = row1 := rfl
      rw [← planned_eq] at h
      have h1 : SameColdOwes row planned := h1
    case' pos =>
      rw [ite_eq_left hasText] at h
      obtain ⟨idle, -, h⟩ := bind_ok_inv h
      obtain ⟨rto, -, h⟩ := bind_ok_inv h
      by_cases idleDue : idle > rto
      case' neg =>
        rw [ite_eq_right idleDue] at h
        let planned := row1
        have planned_eq : planned = row1 := rfl
        rw [← planned_eq] at h
        have h1 : SameColdOwes row planned := h1
      case' pos =>
        rw [ite_eq_left idleDue] at h
        obtain ⟨⟨again, planned⟩, restartRun, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        have restartFrame : SameColdOwes row1 planned := by
          obtain ⟨_, _, _, rfl⟩ := TcpEffect.restart_after_idle_shape iR iM eR eM restartRun
          exact ⟨rfl, rfl⟩
        have h1 : SameColdOwes row planned := h1.trans restartFrame
        by_cases retry : again = true
        case' neg =>
          rw [ite_eq_right retry] at h
        case' pos =>
          rw [ite_eq_left retry] at h
          obtain ⟨-, rfl, -⟩ := Prod.mk.inj (ok_inj h)
          exact ⟨h1.1, Or.inl h1.2⟩
    all_goals
      by_cases hret : p.seq < planned.incarnation.send.max
      · simp only [hret, ↓reduceIte, lift, bind_ok] at h
        by_cases htxt : ((decide (p.text > 0#u64) || ((p.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = true)
        · simp only [htxt, ↓reduceIte] at h
          obtain ⟨⟨allow, row2⟩, hchk, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
          have h2 : SameColdOwes row row2 := by
            obtain ⟨_, _, result, denied, allowed⟩ :=
              TcpLayerRetransAllowed.retransmission_allowed_spec iR iM eR eM planned p.flags now
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hchk.symm.trans result))
            cases allow
            · rw [(denied rfl).2]
              exact h1.trans ⟨rfl, rfl⟩
            · rw [(allowed rfl).1]
              exact h1
          cases allow with
          | true =>
            simp only [↓reduceIte] at h
            obtain ⟨i2, _, h⟩ := bind_ok_inv h
            obtain ⟨o, _, h⟩ := bind_ok_inv h
            cases o with
            | none =>
              rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
              rcases Prod.mk.inj hr with ⟨rfl, _⟩
              exact ⟨h2.1, Or.inl h2.2⟩
            | some b1 =>
              simp only [lift, bind_ok] at h
              rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
              rcases Prod.mk.inj hr with ⟨rfl, _⟩
              exact ⟨h2.1, Or.inl h2.2⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨reached, _, h⟩ := bind_ok_inv h
            obtain ⟨timers, settled, h⟩ := bind_ok_inv h
            obtain ⟨ack, _, h⟩ := bind_ok_inv h
            cases ack with
            | none =>
              rcases Prod.mk.inj (ok_inj h) with ⟨hres, hr⟩
              rcases Prod.mk.inj hr with ⟨rfl, _⟩
              exact ⟨h2.1, Or.inr ⟨rfl, hres.symm⟩⟩
            | some plan =>
              obtain ⟨at_, _, h⟩ := bind_ok_inv h
              obtain ⟨output, _, h⟩ := bind_ok_inv h
              cases output <;> simp only [lift, bind_ok] at h <;>
                rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩ <;>
                rcases Prod.mk.inj hr with ⟨rfl, _⟩ <;>
                exact ⟨h2.1, Or.inl h2.2⟩
        · simp only [htxt, ↓reduceIte] at h
          obtain ⟨i2, _, h⟩ := bind_ok_inv h
          obtain ⟨o, _, h⟩ := bind_ok_inv h
          cases o with
          | none =>
            rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
            rcases Prod.mk.inj hr with ⟨rfl, _⟩
            exact ⟨h1.1, Or.inl h1.2⟩
          | some b1 =>
            simp only [lift, bind_ok] at h
            rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
            rcases Prod.mk.inj hr with ⟨rfl, _⟩
            exact ⟨h1.1, Or.inl h1.2⟩
      · simp only [hret, ↓reduceIte] at h
        obtain ⟨i, _, h⟩ := bind_ok_inv h
        obtain ⟨o, _, h⟩ := bind_ok_inv h
        cases o with
        | none =>
          rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
          rcases Prod.mk.inj hr with ⟨rfl, _⟩
          exact ⟨h1.1, Or.inl h1.2⟩
        | some b1 =>
          simp only [lift, bind_ok] at h
          rcases Prod.mk.inj (ok_inj h) with ⟨_, hr⟩
          rcases Prod.mk.inj hr with ⟨rfl, _⟩
          exact ⟨h1.1, Or.inl h1.2⟩
  | Held =>
    obtain ⟨row2, hhold, h⟩ := bind_ok_inv h
    rcases Prod.mk.inj (ok_inj h) with ⟨hres, hr⟩
    rcases Prod.mk.inj hr with ⟨rfl, _⟩
    cases TcpEffect.hold_to_run iR iM eR eM hhold with
    | @mk self1 room settled harm _ _ =>
      have same : coldBit self1 = coldBit { row1 with owes := false } ∧ self1.owes = false := by
        cases (TcpEffect.arm_persist_effect iR iM eR eM _ now _).mp harm <;> exact ⟨rfl, rfl⟩
      exact ⟨same.1.trans h1.1, Or.inr ⟨same.2, hres.symm⟩⟩
  | Nothing =>
    rcases Prod.mk.inj (ok_inj h) with ⟨hres, hr⟩
    rcases Prod.mk.inj hr with ⟨rfl, _⟩
    exact ⟨h1.1, Or.inr ⟨rfl, hres.symm⟩⟩

#print axioms plan_row_cold_owes

end TcpLayerNoHangs

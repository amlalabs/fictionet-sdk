import TcpLayer.Lemmas.NoHangs.Prepare.Core
import TcpLayer.Effect.Output.Tick
import TcpLayer.Effect.Conn.TimersSettle
import TcpLayer.Effect.Seq.Reached

/-! # The tail of `tick` does not raise a row's weight

`tick_tail_weight`: the delayed-ACK, persist and settle tail of `tick` at
`now` keeps the sending core of the row, and its weight at `now` does not
rise: a reached delayed-ACK timer (8) is stopped and the ACK owed (2). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopTimersBurst
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerNoHangs

theorem tick_tail_weight {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row out : conn.Conn B E)
    (h : TcpEffect.TickTailRun iR iM eR eM row now out) :
    CoreSame row out ∧ out.incarnation.timers.idle = row.incarnation.timers.idle ∧
      rowWeight now.val out ≤ rowWeight now.val row := by
  cases h with
  | @mk ackDue persistDue unsent settled ackRun _ _ settleRun =>
    rw [TcpEffect.settle_eq] at settleRun
    obtain rfl := ok_inj settleRun
    have core : CoreSame row (TcpEffect.tickTailRow row ackDue
        { row.incarnation.timers with
          persist := TcpEffect.tickPersistTimer row persistDue unsent,
          ack := TcpEffect.tickAckTimer row ackDue,
          wake := TcpEffect.wakeOf { row.incarnation.timers with
            persist := TcpEffect.tickPersistTimer row persistDue unsent,
            ack := TcpEffect.tickAckTimer row ackDue } }) :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    suffices paid : 8 * reachedAt (TcpEffect.tickAckTimer row ackDue) now.val +
        2 * (ackBit (TcpEffect.tickTailRow row ackDue
          { row.incarnation.timers with
            persist := TcpEffect.tickPersistTimer row persistDue unsent,
            ack := TcpEffect.tickAckTimer row ackDue,
            wake := TcpEffect.wakeOf { row.incarnation.timers with
              persist := TcpEffect.tickPersistTimer row persistDue unsent,
              ack := TcpEffect.tickAckTimer row ackDue } }) + kaBit row) ≤
        8 * reachedAt row.incarnation.timers.ack now.val + 2 * (ackBit row + kaBit row) from
      ⟨core, rfl, weight_le_core core (le_refl _) (le_refl _)
        (by
          have sum : ∀ {i a a' b b' : Nat}, 8 * a' + 2 * b' ≤ 8 * a + 2 * b →
              8 * (i + a') + 2 * b' ≤ 8 * (i + a) + 2 * b := by omega
          exact sum paid)
        fun _ => ⟨le_refl _, paid⟩⟩
    cases ackDue with
    | true =>
      have hr := (TcpLayerTier1.reached_iff _ _ true ackRun).1 rfl
      have one : reachedAt row.incarnation.timers.ack now.val = 1 := by
        unfold reachedAt; simp only [ite_eq_left_iff, not_and, not_le]; omega
      have hb : ackBit row ≤ 1 := ackBit_le row
      simp only [TcpEffect.tickAckTimer, TcpEffect.tickAckOwed, ackBit, ↓reduceIte, reachedAt_far,
        one]
      unfold ackBit at hb
      omega
    | false =>
      simp only [TcpEffect.tickAckTimer, TcpEffect.tickAckOwed, ackBit, Bool.false_eq_true,
        ↓reduceIte]
      omega

end TcpLayerNoHangs

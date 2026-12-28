import TcpLayer.Lemmas.NoHangs.Prepare.Core
import TcpLayer.Lemmas.Timers.Burst.Rows.IdleDueBurst

/-! # `idle_due` that keeps the row open does not raise its weight

`idle_due_false_weight`: when `idle_due` at `now` leaves the row open, the
row keeps its sending core (`CoreSame`) and its weight at `now` does not
rise. Either nothing was due and the row is as it was, or its idle timer was
reached and is armed past `now` (8 less) while it may owe a keep-alive and an
ACK (`owe_keep_alive`, 2 more each). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopTimersBurst TcpLayerTopTimersBurstRows
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerNoHangs

/-- In SYN-RECEIVED no keep-alive is due, so the step keeps the ACK owed, its
timer and what asks the peer. -/
def AckKept {B E : Type} (row row' : conn.Conn B E) : Prop :=
  row.incarnation.state = .SynReceived →
    row'.incarnation.timers.ack = row.incarnation.timers.ack ∧ ackBit row' = ackBit row ∧
      ∀ e, askBit e row' = askBit e row

/-- `keep_alive_due` that keeps the row open keeps its sending core. -/
theorem keep_alive_due_core {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row kept : conn.Conn B E)
    (h : alive.Conn.keep_alive_due iR iM eR eM row now = ok (false, kept)) :
    CoreSame row kept ∧ kept.reset = row.reset ∧ probeAnsBit kept = probeAnsBit row ∧ AckKept row kept := by
  cases (TcpEffect.keep_alive_due_effect iR iM eR eM row now (false, kept)).mp h with
  | owed eligible =>
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
      fun syn => by rcases eligible with st | st | st <;> cases st.symm.trans syn⟩
  | owedAck eligible =>
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
      fun syn => by rcases eligible with st | st | st <;> cases st.symm.trans syn⟩
  | restart => exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, fun _ => ⟨rfl, rfl, fun _ => rfl⟩⟩

/-- The rearm of `idle_due` that keeps the row open keeps its sending core. -/
theorem idle_rearm_core {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row row' : conn.Conn B E)
    (h : TcpEffect.IdleDueRearm iR iM eR eM row now (false, row')) :
    CoreSame row row' ∧ row'.reset = row.reset ∧ AckKept row row' := by
  cases h with
  | keepAlive _ keep arm =>
    obtain ⟨c, r, _, kept⟩ := keep_alive_due_core iR iM eR eM now row _ keep
    rw [TcpEffect.arm_idle_eq] at arm
    obtain rfl := ok_inj arm
    exact ⟨c.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, r, kept⟩
  | noKeepAlive _ arm =>
    rw [TcpEffect.arm_idle_eq] at arm
    obtain rfl := ok_inj arm
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun _ => ⟨rfl, rfl, fun _ => rfl⟩⟩

/-- **`idle_due` that keeps the row open does not raise its weight.** -/
theorem idle_due_false_weight {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row row' : conn.Conn B E)
    (hnow : row.incarnation.keep_alive_from.val ≤ now.val)
    (hidle : IdleDeadlineOk row)
    (h : alive.Conn.idle_due iR iM eR eM row now = ok (false, row')) :
    CoreSame row row' ∧ rowWeight now.val row' ≤ rowWeight now.val row := by
  have quiet := idle_due_open hnow hidle h
  have hp : probeAnsBit row' = probeAnsBit row := by rw [quiet.frame]; rfl
  have hack := quiet.toIdleKept.ack_le (now := now)
  have hid0 := quiet.idle
  have core : CoreSame row row' ∧ row'.reset = row.reset ∧ AckKept row row' := by
    cases (TcpEffect.idle_due_effect iR iM eR eM row now _).mp h with
    | quiet => exact ⟨CoreSame.refl row, rfl, fun _ => ⟨rfl, rfl, fun _ => rfl⟩⟩
    | rearm _ _ _ _ rearm => exact idle_rearm_core iR iM eR eM now row row' rearm
    | answered _ _ _ _ rearm =>
      obtain ⟨c, r, kept⟩ := idle_rearm_core iR iM eR eM now _ row' rearm
      refine ⟨CoreSame.trans ?_ c, r, kept⟩
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨core.1, ?_⟩
  by_cases early : timerReached row.incarnation.timers.idle now = 0
  · rw [quiet.same early]
  · have one : timerReached row.incarnation.timers.idle now = 1 := by
      have := timerReached_le row.incarnation.timers.idle now; omega
    have hr : resetBit row' = resetBit row := by unfold resetBit; rw [core.2.1]
    refine weight_le_core core.1 (le_of_eq hp) (le_of_eq hr) ?_ fun syn => ?_
    case refine_2 =>
      obtain ⟨timer, ack, ka⟩ := core.2.2 syn
      rw [timer, ack, ka, reachedAt_val, reachedAt_val, one, hid0]
      exact ⟨Nat.zero_le _, le_refl _⟩
    rw [reachedAt_val, reachedAt_val, reachedAt_val, reachedAt_val, one, hid0]
    have := ackBit_le row'
    have := askBit_le now.val row'
    omega

end TcpLayerNoHangs

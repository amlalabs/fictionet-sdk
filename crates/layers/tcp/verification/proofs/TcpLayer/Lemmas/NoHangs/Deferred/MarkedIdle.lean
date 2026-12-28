import TcpLayer.Effect.Alive.Rearmed
import TcpLayer.Lemmas.Timers.RowTimers
import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Lemmas.NoHangs.Deferred.PlanRowColdOwes

/-! # What marking a row deferred does to its idle timer

`deferRow_idle`: the mark `deferred_chosen` puts on a row (`deferRow` of the
row `arm_deferred_first` armed) brings its idle timer forward to a time already
reached only when the row is in SYN-RECEIVED, was not marked and has SND.NXT
back at SND.UNA: there the mark lets the user timeout run without the next
retransmission (`TcpEffect.putOff`). When `arm_deferred_first` arms a fresh
deferred handoff at `now`, any user timeout it starts lies strictly after `now`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec.HostForm
open TcpLayerTopInv
open TcpLayerTopTimersChosen (deferRow)

set_option autoImplicit false

namespace TcpLayerNoHangs

/-- The row `arm_deferred_first` armed at `now`: the row itself, or the row whose timer or count started. -/
def ArmedOf {B E : Type} (now : U64) (c armed : conn.Conn B E) : Prop :=
  armed = c ∨ ∃ plan, TcpEffect.ArmsDeferred c plan ∧ armed = TcpEffect.armDeferredRow c now

/-- What `arm_deferred_first` leaves has that shape. -/
theorem ArmedOf.of_run {B E : Type} {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {now : U64} {c armed : conn.Conn B E} {plan : output.Plan}
    (run : output.Conn.arm_deferred_first bR bM eR eM c plan now = ok armed) : ArmedOf now c armed :=
  (TcpEffect.arm_deferred_first_shape _ _ _ _ run).imp id fun started => ⟨plan, started⟩

theorem deferRow_idle {B E : Type} {now : U64} {c armed : conn.Conn B E} (held : TcpLayerRowTimers.RowTimers c)
    (inputs : TcpLayerRowTimers.TimerInputs c) (lt : now.val < seq.FAR.val)
    (arm : ArmedOf now c armed) :
    (c.incarnation.state = .SynReceived ∧ coldBit c = 0 ∧
        c.incarnation.send.next.val ≤ c.incarnation.send.una.val) ∨
      c.incarnation.timers.idle.val ≤ (deferRow armed).incarnation.timers.idle.val ∨
      now.val < (deferRow armed).incarnation.timers.idle.val := by
  have iss : HasFourTuple c.incarnation.state → c.incarnation.send.iss.val ≤ c.incarnation.send.una.val :=
    fun four => (inputs.clocks four).1
  rcases arm with same | ⟨plan, why, rfl⟩
  · subst armed
    by_cases syn : c.incarnation.state = .SynReceived
    · by_cases gone : TcpEffect.resendLeft c = false
      · obtain ⟨back, clear⟩ := TcpEffect.resendLeft_eq_false_iff.mp gone
        exact .inl ⟨syn, clear, back⟩
      · refine .inr (.inl ?_)
        exact TcpLayerRowTimers.putOff_idle_left iss held.idle_eq (Bool.eq_true_of_not_eq_false gone)
    · refine .inr (.inl ?_)
      exact Nat.le_of_eq (congrArg (fun timers : conn.Timers => timers.idle.val)
        (TcpLayerRowTimers.putOff_timers true syn)).symm
  · let set : conn.Conn B E := { c with
      incarnation.retrans := TcpEffect.armDeferredRetrans c now
      incarnation.timers := TcpEffect.armDeferredTimers c now }
    have hsince : TcpEffect.undeliveredSince set = now := by
      unfold TcpEffect.undeliveredSince
      split
      · next shut =>
        have acked : c.incarnation.send.una ≠ c.incarnation.send.iss := fun same =>
          absurd (congrArg UScalar.val same) shut.2.ne'
        exact ite_eq_left (Bool.and_eq_true_iff.mpr ⟨decide_eq_true acked, decide_eq_true shut.1⟩)
      · next opened =>
        cases handoff : c.incarnation.retrans.first_handoff with
        | None => exact TcpEffect.armDeferredRetrans_since_first now handoff
        | Deferred =>
          obtain ⟨acked, closed⟩ := Bool.and_eq_true_iff.mp (why.again handoff).1
          exact absurd ⟨of_decide_eq_true closed, (iss (four_of_live why.live.1 why.live.2.1)).lt_of_ne fun same =>
            of_decide_eq_true acked (UScalar.eq_of_val_eq same.symm)⟩ opened
    change _ ∨ _ ∨ now.val < (TcpEffect.putOff true (TcpEffect.rearmed set)).incarnation.timers.idle.val
    cases hi : c.incarnation.idle with
    | Off =>
      have idleOff : TcpLayerIdleOn.idleOn set = false := by simp [TcpLayerIdleOn.idleOn, set, hi]
      have rearmsOff : TcpEffect.rearms set = false := by simp [TcpEffect.rearms, idleOff]
      refine .inr (.inl ?_)
      change c.incarnation.timers.idle.val ≤ (TcpEffect.putOff true (TcpEffect.rearmed set)).incarnation.timers.idle.val
      rw [TcpEffect.rearmed_off idleOff, TcpEffect.putOff_marked true rearmsOff]
      exact Nat.le_refl _
    | On =>
      have idleOn : TcpLayerIdleOn.idleOn set = true := by simp [TcpLayerIdleOn.idleOn, set, hi]
      have kaLe : c.incarnation.timers.idle.val ≤ keepAliveDeadline c := by
        rw [held.idle_eq hi]; exact Nat.min_le_left _ _
      have idleLeFar : c.incarnation.timers.idle.val ≤ seq.FAR.val :=
        TcpLayerTopTimersTickRow.u64_val_le_far c.incarnation.timers.idle
      have hrearmed : TcpEffect.rearmed set = TcpEffect.armed set := TcpEffect.rearmed_on idleOn
      by_cases hp : TcpEffect.halfOpenPassive set = true
      · refine .inr (.inl ?_)
        change c.incarnation.timers.idle.val ≤ (TcpEffect.putOff true (TcpEffect.rearmed set)).incarnation.timers.idle.val
        have rearmsOn : TcpEffect.rearms (TcpEffect.armed set) = true := by
          simp only [TcpEffect.rearms, Bool.and_eq_true]
          exact ⟨hp, idleOn⟩
        rw [hrearmed, TcpEffect.putOff_armed true rearmsOn]
        change c.incarnation.timers.idle.val ≤
          (TcpEffect.lesser (TcpEffect.keepAliveAt (TcpEffect.marked true (TcpEffect.armed set)))
            (TcpEffect.userTimeoutAt (TcpEffect.marked true (TcpEffect.armed set)))).val
        rw [TcpEffect.lesser_val, TcpLayerTopTimersTickRow.keepAliveAt_val_eq,
          TcpLayerTopTimersTickRow.userTimeoutAt_val_eq (TcpEffect.marked true (TcpEffect.armed set)) iss]
        have hutFar : userTimeoutDeadline (TcpEffect.marked true (TcpEffect.armed set)) = seq.FAR.val := by
          have hund : TcpEffect.undelivered (TcpEffect.marked true (TcpEffect.armed set)) = true :=
            TcpEffect.undelivered_iff.mpr (.inr (.inl rfl))
          have hhp : TcpEffect.halfOpenPassive (TcpEffect.marked true (TcpEffect.armed set)) = true := hp
          have hzero : (TcpEffect.marked true (TcpEffect.armed set)).incarnation.retrans.retransmissions = 0#u8 := rfl
          unfold userTimeoutDeadline
          simp only [hund, hhp, hzero, ↓reduceIte]
          split_ifs <;> rfl
        rw [hutFar]
        exact Nat.le_min.mpr ⟨kaLe, idleLeFar⟩
      · have hpF : TcpEffect.halfOpenPassive set = false := Bool.eq_false_iff.mpr hp
        have hpA : TcpEffect.halfOpenPassive (TcpEffect.armed set) = false := hpF
        have hval : (TcpEffect.putOff true (TcpEffect.rearmed set)).incarnation.timers.idle.val =
            min (keepAliveDeadline c) (userTimeoutDeadline set) := by
          rw [hrearmed, TcpEffect.putOff_of_not_half_open true hpA]
          change (TcpEffect.lesser (TcpEffect.keepAliveAt set) (TcpEffect.userTimeoutAt set)).val = _
          rw [TcpEffect.lesser_val, TcpLayerTopTimersTickRow.keepAliveAt_val_eq,
            TcpLayerTopTimersTickRow.userTimeoutAt_val_eq set iss]
          rfl
        have hutCase : userTimeoutDeadline set = seq.FAR.val ∨ now.val < userTimeoutDeadline set := by
          have hund : TcpEffect.undelivered set = true := TcpEffect.undelivered_iff.mpr (.inr (.inl rfl))
          unfold userTimeoutDeadline
          simp only [hund, hpF, Bool.false_eq_true, ↓reduceIte]
          split_ifs with h1 h2
          · exact .inl rfl
          · exact .inl rfl
          · right
            have hne : c.settings.user_timeout_ms ≠ seq.FAR := fun hfar => h1 (.inl hfar)
            have hpos : 1 ≤ c.settings.user_timeout_ms.val := (inputs.user_timeout_ms.resolve_left hne).1
            change now.val < min ((TcpEffect.undeliveredSince set).val +
              c.settings.user_timeout_ms.val) seq.FAR.val
            rw [hsince]
            omega
        rcases hutCase with hfar | hfut
        · refine .inr (.inl ?_)
          change c.incarnation.timers.idle.val ≤ (TcpEffect.putOff true (TcpEffect.rearmed set)).incarnation.timers.idle.val
          rw [hval, hfar]
          exact Nat.le_min.mpr ⟨kaLe, idleLeFar⟩
        · by_cases hmin : keepAliveDeadline c ≤ userTimeoutDeadline set
          · refine .inr (.inl ?_)
            change c.incarnation.timers.idle.val ≤ (TcpEffect.putOff true (TcpEffect.rearmed set)).incarnation.timers.idle.val
            rw [hval, Nat.min_eq_left hmin]
            exact kaLe
          · refine .inr (.inr ?_)
            rw [hval, Nat.min_eq_right (Nat.le_of_not_le hmin)]
            exact hfut

end TcpLayerNoHangs
